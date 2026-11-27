#!/usr/bin/env python3
"""Save compile-checked changes to Lean import headers."""

import argparse
import asyncio
from collections import Counter, deque
from contextlib import contextmanager
import difflib
import errno
import fcntl
from functools import cache
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

if __package__:
    from .detect_inefficient_imports import IMPORT_RE, compose_imports, header_imports
else:
    from detect_inefficient_imports import IMPORT_RE, compose_imports, header_imports


TOOL_MODULE = 'ImportGraph.Tools.MinImports'
SUGGESTION = Path(__file__).with_name('ImportSuggestion.lean').resolve()
ARTIFACT_SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
DETECTOR_MARKERS = re.compile(r'(?:[ \t]*--[ \t]*inefficient[ \t]+import)+[ \t]*\Z')
PROGRESS_PATH = Path('scripts/imports/.minimize-imports-progress.json')
# These versions used the same completed-module records.
LEGACY_MINIMIZER_DIGESTS = {
    1: 'bcb5a70d08617436a0ac4e343d37b758c18ad0cfb713af155b1c7779ab583e69',
    2: 'fb414bafbe14d399c2d80740a3de7af7aa6341e2dadbcb6841777d1ee12fa999',
    3: '9ce1fc5524d409e39dfd21eefcc9fb78db1e780884cd2dbe779c021e5413fde5',
}


def read_source(path):
    return path.read_bytes().decode('utf-8')


def digest(source):
    return sha256(source.encode()).hexdigest()


def sync_directory(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic_write(path, source, *, expected=None):
    if path.resolve() != path:
        raise ValueError(f'Cannot save through a symbolic link at {path}')
    fd, temporary = tempfile.mkstemp(prefix=f'.{path.name}.', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as output:
            if expected is not None:
                os.fchmod(output.fileno(), stat.S_IMODE(path.stat().st_mode))
            output.write(source.encode())
            output.flush()
            os.fsync(output.fileno())
        if expected is not None and (path.resolve() != path or read_source(path) != expected):
            raise ValueError(f'{path} changed before it could be saved')
        os.replace(temporary, path)
        sync_directory(path.parent)
    finally:
        Path(temporary).unlink(missing_ok=True)


@contextmanager
def checkout_lock(root):
    fd = os.open(root, os.O_RDONLY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise ValueError(f'A minimizer is already running in {root}') from error
        yield
    finally:
        os.close(fd)


class Checkpoint:
    def __init__(self, compiler, paths, current, selected, accept_edit=None):
        root = compiler.root
        self.path = root / PROGRESS_PATH
        for path in paths.values():
            if path.resolve() != path or not path.is_relative_to(root):
                raise ValueError(f'Expected a regular source path in {root}: {path}')
        config = [root / name for name in ('lean-toolchain', 'lakefile.toml', 'lakefile.lean',
                                           'lake-manifest.json')]
        script = Path(__file__).resolve()
        tools = [script, SUGGESTION, SUGGESTION.with_name('detect_inefficient_imports.py')]
        settings = {
            'version': 4,
            'files': {name: str(path.relative_to(root)) for name, path in paths.items()},
            'selected': sorted(selected),
            'configuration': {str(path): sha256(path.read_bytes()).hexdigest() if path.exists() else None
                              for path in config + tools},
            'artifact_paths': [str(path) for path in compiler.original_artifacts],
            'source_path': compiler.env.get('LEAN_SRC_PATH'),
        }
        if self.path.resolve() != self.path:
            raise ValueError(f'Expected a regular checkpoint file at {self.path}')
        if not self.path.exists():
            if accept_edit is not None:
                raise ValueError('--accept-baseline-edit requires a pending checkpoint')
            self.state = {'settings': settings, 'inputs': {n: digest(s) for n, s in current.items()},
                          'completed': {}, 'failures': {}, 'recheck': [], 'forwarding': {}, 'deleted': {}}
            self.originals = current
            self.needs_flush = True
            return

        self.state = json.loads(read_source(self.path))
        saved_settings = self.state.get('settings') if isinstance(self.state, dict) else None
        if not isinstance(saved_settings, dict):
            raise ValueError(f'Invalid checkpoint in {self.path}')
        saved_files = saved_settings.get('files')
        saved_selected = saved_settings.get('selected')
        if (not isinstance(saved_files, dict) or not isinstance(saved_selected, list)
                or not all(isinstance(n, str) and n in saved_files for n in saved_selected)):
            raise ValueError(f'Invalid checkpoint in {self.path}')
        comparable = dict(settings, files=saved_files, selected=saved_selected)
        version = saved_settings.get('version')
        self.needs_flush = isinstance(version, int) and version in LEGACY_MINIMIZER_DIGESTS
        if self.needs_flush:
            comparable.update(version=version, configuration={
                **settings['configuration'], str(script): LEGACY_MINIMIZER_DIGESTS[version]})
        if saved_settings != comparable:
            differing = sorted(key for key in saved_settings.keys() | comparable.keys()
                               if saved_settings.get(key) != comparable.get(key))
            raise ValueError(f"Checkpoint settings changed in {self.path} ({', '.join(differing)}). "
                             'Resume with the same Lean and Lake environment and minimizer tools.')
        if self.needs_flush and version < 3:
            self.state.update(recheck=[], forwarding={}, deleted={})
            self.state.setdefault('failures', {})
        inputs = self.state.get('inputs')
        completed = self.state.get('completed')
        failures = self.state.get('failures')
        recheck = self.state.get('recheck')
        forwarding = self.state.get('forwarding')
        deleted = self.state.get('deleted')
        if (not isinstance(inputs, dict) or inputs.keys() != saved_files.keys()
                or not isinstance(completed, dict) or not completed.keys() <= saved_files.keys()
                or not isinstance(failures, dict) or not failures.keys() <= saved_files.keys()
                or not all(isinstance(detail, str) for detail in failures.values())
                or not completed.keys().isdisjoint(failures)
                or not isinstance(recheck, list) or not all(isinstance(n, str) and n in saved_files for n in recheck)
                or not isinstance(forwarding, dict) or not forwarding.keys() <= saved_files.keys()
                or not all(isinstance(headers, list) and all(isinstance(h, str) for h in headers)
                           for headers in forwarding.values())
                or not isinstance(deleted, dict) or not deleted.keys().isdisjoint(saved_files)
                or not all(isinstance(path, str) for path in deleted.values())):
            raise ValueError(f'Invalid checkpoint in {self.path}')
        if accept_edit is not None and accept_edit not in paths.values():
            raise ValueError(f'{accept_edit} is outside the checkpoint')
        self.originals = {}
        changed = set()
        for name, source in current.items():
            if name not in saved_files:
                self.originals[name] = source
                continue
            record = completed.get(name, {})
            if name in completed and (not isinstance(record, dict) or not isinstance(record.get('before'), str)
                                      or not isinstance(record.get('build'), bool)
                                      or not isinstance(record.get('applied', False), bool)):
                raise ValueError(f'Invalid saved result for {paths[name]}')
            original = record.get('original', source)
            after = record.get('after', original)
            if not isinstance(original, str) or not isinstance(after, str):
                raise ValueError(f'Invalid saved source for {paths[name]}')
            expected = (after,) if record.get('applied') else (original, after)
            original_hash = digest(original)
            if record:
                if 'original' in record or 'after' in record:
                    valid = ('original' in record and 'after' in record and original_hash == inputs[name]
                             and digest(after) == record.get('result'))
                else:
                    valid = inputs[name] == record.get('result') and not record.get('applied')
                if not valid:
                    raise ValueError(f'Saved result for {paths[name]} is corrupt')
            if original_hash != inputs[name] or source not in expected:
                changed.add(name)
            self.originals[name] = original
        added = current.keys() - saved_files.keys()
        removed = saved_files.keys() - current.keys()
        retargeted = (selected ^ set(saved_selected)) - added - removed
        relocated = {name for name in current.keys() & saved_files.keys()
                     if settings['files'][name] != saved_files[name]}
        if changed or added or removed or retargeted or relocated:
            explicitly_accepted = (not (added or removed or retargeted or relocated)
                                   and len(changed) == 1 and accept_edit is not None)
            if explicitly_accepted:
                name = next(iter(changed))
                explicitly_accepted = (paths[name] == accept_edit and name not in completed and name not in failures
                                       and all(name not in imported_modules(s) for n in current if n != name
                                               for s in (current[n], self.originals[n])))
            if not explicitly_accepted:
                for name in sorted(changed | relocated):
                    print(f"{settings['files'][name]} changed since the checkpoint was created", file=sys.stderr)
                for name in sorted(added):
                    print(f"New file {settings['files'][name]}", file=sys.stderr)
                for name in sorted(removed):
                    label = 'Dropped from scope' if (root / saved_files[name]).is_file() else 'Deleted file'
                    print(f'{label} {saved_files[name]}', file=sys.stderr)
                for name in sorted(retargeted):
                    print(f"Target selection changed for {settings['files'][name]}", file=sys.stderr)
                print('Resume using the current files? [y/N] ', end='', file=sys.stderr, flush=True)
                if sys.stdin.readline().strip().lower() not in {'y', 'yes'}:
                    raise ValueError('Resume cancelled')
            self.reconcile(root, current, removed, changed | added | removed | retargeted | relocated)
        self.state['settings'] = settings
        print(f'Resuming from {self.path} ({len(self.completed)} completed modules)', file=sys.stderr)

    def reconcile(self, root, current, removed, changed):
        importers = {}
        for name, source in current.items():
            for dependency in imported_modules(source) | imported_modules(self.originals[name]):
                importers.setdefault(dependency, set()).add(name)
        invalidated = set(changed)
        pending = list(changed)
        while pending:
            for importer in importers.get(pending.pop(), ()):
                if importer not in invalidated:
                    invalidated.add(importer)
                    pending.append(importer)

        saved_files = self.state['settings']['files']
        old_graph = ImportGraph(dict(self.originals), ())
        for name in invalidated:
            record = self.completed.pop(name, {})
            self.failures.pop(name, None)
            if name in removed:
                del self.state['inputs'][name]
                self.state['forwarding'].pop(name, None)
                if not (root / saved_files[name]).is_file():
                    self.state['deleted'][name] = saved_files[name]
                continue
            self.state['deleted'].pop(name, None)
            source = current[name]
            if 'original' in record and (record.get('applied') or source == record['after']):
                header = old_graph.lost_import_header(record['original'], record['after'])
                if header:
                    history = self.state['forwarding'].setdefault(name, [])
                    if header not in history:
                        history.append(header)
            self.state['inputs'][name] = digest(source)
            self.originals[name] = source
        self.state['recheck'] = sorted((set(self.state['recheck']) | invalidated) & current.keys())
        self.needs_flush = True
        print(f'Reconciled checkpoint. Rechecking {len(invalidated & current.keys())} affected modules.',
              file=sys.stderr)

    @property
    def completed(self):
        return self.state['completed']

    @property
    def failures(self):
        return self.state['failures']

    def flush(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        atomic_write(self.path, json.dumps(self.state, ensure_ascii=False) + '\n')

    def save(self, name, path, original, before, after, build):
        current = read_source(path)
        record = self.completed.get(name)
        if record is not None:
            expected = (after,) if record.get('applied') else (original, after)
            if current not in expected:
                raise ValueError(f'{path} changed since the checkpoint was created')
        else:
            if current != original:
                raise ValueError(f'{path} changed during the run')
            record = {'before': digest(before), 'result': digest(after), 'build': build}
            if original != after:
                record.update(original=original, after=after)
            self.completed[name] = record
            # Record the intended write durably so either side of a crash is recoverable.
            self.flush()
        if current != after:
            atomic_write(path, after, expected=original)
            print(f'Saved {path}', file=sys.stderr)
        if original != after and not record.get('applied'):
            record['applied'] = True
            self.flush()

    def finish(self):
        self.path.unlink()
        sync_directory(self.path.parent)


def imports_of(source):
    return list(header_imports(source.splitlines(keepends=True)))


def command_of(match):
    return ' '.join(match['command'].split())


def commands(source):
    return Counter(command_of(match) for _, match, _, _ in imports_of(source))


def imported_modules(source):
    return {match['name'] for _, match, _, _ in imports_of(source)}


def remove_detector_markers(source):
    lines = source.splitlines(keepends=True)
    for index, match, depth, _ in list(header_imports(lines)):
        if depth:
            continue
        line = lines[index]
        body = line.rstrip('\r\n')
        end = match.end('command')
        suffix = DETECTOR_MARKERS.sub('', body[end:])
        lines[index] = body[:end] + suffix + line[len(body):]
    return ''.join(lines)


def option_entries(table, prefix=''):
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            yield from option_entries(value, name + '.')
        else:
            yield name, value


class Compiler:
    def __init__(self, root, scratch, jobs):
        self.root = root
        self.sources = scratch / 'src'
        self.builds = scratch / 'build'
        self.artifacts = scratch / 'lib'
        self.baseline_sources = scratch / 'baseline-src'
        self.baseline_builds = scratch / 'baseline-build'
        self.baseline_artifacts = scratch / 'baseline-lib'
        self.jobs = jobs
        self.slots = asyncio.Condition()
        self.in_use = 0
        self.waiting_alone = 0
        self.processes = 0
        self.peak_processes = 0
        nice = shutil.which('nice')
        self.priority = [nice, '-n', '15'] if nice else []
        self.env = dict(os.environ, LEAN_NUM_THREADS='1')
        lake = subprocess.run([*self.priority, 'lake', 'env'], cwd=root, env=self.env,
                              capture_output=True, text=True, check=True)
        for line in lake.stdout.splitlines():
            key, _, value = line.partition('=')
            if key in {'PATH', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LD_LIBRARY_PATH'}:
                self.env[key] = value
        self.original_artifacts = [Path(p).resolve() for p in
                                   self.env.get('LEAN_PATH', '').split(os.pathsep) if p]
        path = self.env.get('LEAN_PATH', '')
        self.baseline_env = dict(self.env, LEAN_PATH=os.pathsep.join([str(self.baseline_artifacts), path]))
        self.env['LEAN_PATH'] = os.pathsep.join([str(self.artifacts), path])
        config_path = root / 'lakefile.toml'
        self.config = tomllib.loads(config_path.read_text()) if config_path.exists() else {}

    async def run_lean(self, args, *, baseline=False):
        command = [*self.priority, 'lean', *args]
        env = self.baseline_env if baseline else self.env
        proc = await asyncio.create_subprocess_exec(*command, cwd=self.root, env=env,
                                                    stdout=asyncio.subprocess.PIPE,
                                                    stderr=asyncio.subprocess.PIPE)
        self.processes += 1
        self.peak_processes = max(self.peak_processes, self.processes)
        try:
            stdout, stderr = await proc.communicate()
        except asyncio.CancelledError:
            if proc.returncode is None:
                try:
                    proc.kill()
                except ProcessLookupError:
                    pass
            await proc.wait()
            raise
        finally:
            self.processes -= 1
        return subprocess.CompletedProcess(command, proc.returncode, stdout.decode(errors='replace'),
                                           stderr.decode(errors='replace'))

    async def lean(self, args, *, baseline=False):
        for retry_alone in (False, True):
            slots = self.jobs if retry_alone else 1
            async with self.slots:
                if retry_alone:
                    self.waiting_alone += 1
                    try:
                        await self.slots.wait_for(lambda: self.in_use == 0)
                        self.in_use += slots
                    finally:
                        self.waiting_alone -= 1
                        self.slots.notify_all()
                else:
                    await self.slots.wait_for(lambda: self.in_use < self.jobs and not self.waiting_alone)
                    self.in_use += slots
            resource_error = None
            try:
                try:
                    result = await self.run_lean(args, baseline=baseline)
                    if result.returncode:
                        output = result.stderr + result.stdout
                        if 'failed to create thread' in output or 'Resource temporarily unavailable' in output:
                            resource_error = output.strip()
                except OSError as error:
                    if error.errno != errno.EAGAIN:
                        raise
                    resource_error = str(error)
            finally:
                async with self.slots:
                    self.in_use -= slots
                    self.slots.notify_all()
            if resource_error is None:
                return result
            if not retry_alone:
                print('Lean hit a task limit. Retrying this command alone.', file=sys.stderr)
        raise ValueError(f'Lean could not run under the task limit\n{resource_error}')

    def setup(self, module, path):
        options = dict(option_entries(self.config.get('leanOptions', {})))
        for library in self.config.get('lean_lib', []):
            name = library['name']
            if module == name or module.startswith(name + '.'):
                options.update(option_entries(library.get('leanOptions', {})))
        options['Elab.async'] = False
        setup_file = path.with_suffix('.setup.json')
        setup_file.write_text(json.dumps({
            'name': module, 'package': self.config.get('name'), 'isModule': False,
            'options': options, 'importArts': {}, 'dynlibs': [], 'plugins': [],
        }))
        return setup_file

    def stage(self, module, source, *, baseline=False):
        sources = self.baseline_sources if baseline else self.sources
        path = sources.joinpath(*module.split('.')).with_suffix('.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source.encode())
        return path

    def prepare_artifacts(self, modules, *, baseline=False):
        artifacts = self.baseline_artifacts if baseline else self.artifacts
        for package in sorted({module.partition('.')[0] for module in modules}):
            # Lean selects an artifact directory for the entire namespace prefix.
            for root in self.original_artifacts:
                directory = root / package
                if not directory.is_dir() and not (root / f'{package}.olean').is_file():
                    continue
                files = [root / (package + suffix) for suffix in ARTIFACT_SUFFIXES]
                links = [file for file in files if file.is_file()]
                for parent, _, names in os.walk(directory):
                    links.extend(Path(parent) / name for name in names
                                 if name.endswith(ARTIFACT_SUFFIXES))
                for file in links:
                    link = artifacts / file.relative_to(root)
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(file)
                break
    def publish_artifact(self, module, *, baseline=False):
        artifacts = self.baseline_artifacts if baseline else self.artifacts
        builds = self.baseline_builds if baseline else self.builds
        stem = artifacts.joinpath(*module.split('.'))
        compiled = builds.joinpath(*module.split('.'))
        stem.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ARTIFACT_SUFFIXES:
            output = compiled.with_suffix(suffix)
            destination = stem.with_suffix(suffix)
            if output.is_file():
                output.replace(destination)
            else:
                destination.unlink(missing_ok=True)

    async def compile(self, module, source, *, build=False, baseline=False):
        path = self.stage(module, source, baseline=baseline)
        setup_file = self.setup(module, path)
        sources = self.baseline_sources if baseline else self.sources
        args = ['--threads=1', '--setup', str(setup_file), '-R', str(sources)]
        if build:
            builds = self.baseline_builds if baseline else self.builds
            artifact = builds.joinpath(*module.split('.')).with_suffix('.olean')
            artifact.parent.mkdir(parents=True, exist_ok=True)
            args += ['-o', str(artifact)]
        result = await self.lean([*args, str(path)], baseline=baseline)
        if result.returncode not in (0, 1):
            raise ValueError(f'{module}: Lean could not run\n{result.stderr.strip()}')
        return result

    async def suggestion(self, module, source, command='#min_imports'):
        newline = '\r\n' if '\r\n' in source else '\n'
        if newline == '\r\n' and source.count('\r\n') != source.count('\n'):
            return None
        source = source.replace('\r\n', '\n')
        imports = imports_of(source)
        if not imports or not imports[0][3]:
            return None
        tool = TOOL_MODULE if command == '#min_imports' else 'ImportGraph.Tools.NormImports'
        injected = all(match['name'] != tool for _, match, _, _ in imports)
        instrumented = add_imports(source, [f'meta import {tool}']) if injected else source
        path = self.stage(module, instrumented + f'\n{command}\n')
        output = path.with_suffix('.suggestion.json')
        setup_file = self.setup(module, path)
        result = await self.lean(['--threads=1', '-DElab.async=false', '--run', str(SUGGESTION), str(path),
                                  str(setup_file), str(output), str(len(instrumented.encode()) + 1)])
        if result.returncode:
            return None
        edit = json.loads(output.read_text())
        if edit is None:
            return None
        encoded = instrumented.encode()
        start, end = edit['start'], edit['end']
        if not 0 <= start <= end <= len(encoded):
            return None
        candidate = (encoded[:start] + edit['text'].encode() + encoded[end:]).decode()
        if injected:
            lines = candidate.splitlines(keepends=True)
            for index, match, _, _ in reversed(list(header_imports(lines))):
                if match['name'] == tool:
                    del lines[index]
            candidate = ''.join(lines)
        return candidate.replace('\n', newline)


class ImportGraph:
    def __init__(self, sources, source_roots):
        self.sources = sources
        self.source_roots = source_roots

    @cache
    def dependencies(self, module):
        path = Path(*module.split('.')).with_suffix('.lean')
        for root in self.source_roots:
            file = root / path
            if file.is_file():
                return read_source(file)
        return ''

    def children(self, match, module_mode, source=None):
        name = match['name']
        if source is None:
            source = self.sources.get(name)
        if source is None:
            source = self.dependencies(name)
        return self.composed_children(source, command_of(match), module_mode)

    @cache
    def composed_children(self, source, command, module_mode):
        return tuple(compose_imports(source.splitlines(keepends=True), IMPORT_RE.fullmatch(command), module_mode))

    def lost_import_header(self, original, after):
        lost = set(commands(original) - commands(after))
        if not lost:
            return ''
        module_mode = imports_of(original)[0][3]
        pending = list(lost)
        while pending:
            match = IMPORT_RE.fullmatch(pending.pop())
            if match['name'] in self.sources:
                # Several saved edits may have removed successive links in the same import chain.
                dependencies = set(self.children(match, module_mode)) - lost
                lost.update(dependencies)
                pending.extend(dependencies)
        return ('module\n' if module_mode else '') + ''.join(f'{command}\n' for command in sorted(lost))

    def implied(self, roots, module_mode, wanted):
        reachable = set()
        pending = deque(roots)
        while pending and not wanted <= reachable:
            command = pending.popleft()
            if command in reachable:
                continue
            reachable.add(command)
            match = IMPORT_RE.fullmatch(command)
            if match['public'] or match['all']:
                phase = 'meta ' if match['meta'] else ''
                reachable.add(f'{phase}import {match["name"]}')
            pending.extend(self.children(match, module_mode))
        return reachable

    def additions(self, consumer, changed_module, previous, excluded=()):
        imports = imports_of(consumer)
        if not imports:
            return []
        module_mode = imports[0][3]
        candidates = dict.fromkeys(
            item for _, match, _, _ in imports if match['name'] == changed_module
            for item in self.children(match, module_mode, previous)
            if IMPORT_RE.fullmatch(item)['name'] not in excluded
        )
        available = self.implied(commands(consumer), module_mode, candidates.keys())
        candidates = {item: None for item in candidates if item not in available}
        for item in list(candidates):
            others = candidates.keys() - {item}
            if item in self.implied(others, module_mode, {item}):
                del candidates[item]
        return list(candidates)


def rewrite_line(line, match, replacements):
    newline = '\r\n' if line.endswith('\r\n') else '\n'
    start, end = match.span('command')
    prefix, suffix = line[:start], line[end:]
    if not replacements and not (prefix.strip() or suffix.strip()):
        return []
    return (prefix + newline.join(replacements) + suffix).splitlines(keepends=True)


class CompileFailure(ValueError):
    def __init__(self, module, purpose, details):
        super().__init__(f'{module}: {purpose} failed to compile\n{details}')
        self.details = details


class PreexistingFailure(Exception):
    pass


async def require_compiles(compiler, module, source, purpose, *, build=False, baseline=False):
    result = await compiler.compile(module, source, build=build, baseline=baseline)
    if result.returncode:
        sources = compiler.baseline_sources if baseline else compiler.sources
        output = (result.stdout + result.stderr).strip().replace(str(sources) + '/', '')
        lines = output.splitlines()
        first_error = next((index for index, line in enumerate(lines)
                            if re.search(r'(?:^|: )error[:(]', line)), 0)
        details = '\n'.join(lines[first_error:first_error + 8])
        raise CompileFailure(module, purpose, details)


class OriginalBaseline:
    def __init__(self, compiler, originals, dependencies, ordering, rebuilt, roots, history, deleted):
        self.compiler = compiler
        self.sources = dict(originals) if history else originals
        self.dependencies = dict(dependencies) if history else dependencies
        self.ordering = ordering
        self.rebuilt = rebuilt
        self.history = history
        self.deleted = deleted
        self.graph = ImportGraph(self.sources, roots)
        self.unplanned = set(ordering)
        self.restored = set()
        self.reconciled = set()
        self.lock = asyncio.Lock()
        self.prepared = False

    def prepare(self, name):
        if not self.prepared:
            self.compiler.prepare_artifacts(self.sources if self.history else self.ordering, baseline=True)
            self.prepared = True
        if not self.history or name not in self.unplanned:
            return
        # Replay only forwards inherited at reconciliation. Forwards from this run
        # would hide regressions caused by its minimization decisions.
        needed = {}
        pending = [name]
        while pending:
            module = pending.pop()
            if module not in needed:
                needed[module] = self.ordering[module] & self.unplanned
                pending.extend(needed[module])
        for module in TopologicalSorter(needed).static_order():
            original = self.sources[module]
            source, _ = forward_imports(self.graph, original, self.history, self.unplanned | self.deleted.keys())
            self.sources[module] = source
            self.dependencies[module] = imported_modules(source) & self.sources.keys()
            if source != original or self.dependencies[module] & self.reconciled:
                self.reconciled.add(module)
            self.unplanned.remove(module)

    async def failure(self, name, error, affected):
        if not affected and not self.history:
            return error.details
        async with self.lock:
            self.prepare(name)
            if not affected and name not in self.reconciled:
                return error.details
            # Reconciled headers can introduce prerequisites that weren't in the staged
            # dependency chain. Compile that baseline from its own local sources.
            build = self.sources.keys() if self.history else self.rebuilt
            needed = {}
            pending = [name]
            while pending:
                module = pending.pop()
                if module not in needed:
                    needed[module] = (self.dependencies[module] & build) - self.restored
                    pending.extend(needed[module])
            for dependency in TopologicalSorter(needed).static_order():
                if dependency == name:
                    continue
                try:
                    await require_compiles(self.compiler, dependency, self.sources[dependency],
                                           'original dependency', build=True, baseline=True)
                except CompileFailure as error:
                    raise ValueError(f'{name}: could not reconstruct the original dependencies\n{error}') from error
                self.compiler.publish_artifact(dependency, baseline=True)
                self.restored.add(dependency)
            try:
                await require_compiles(self.compiler, name, self.sources[name], 'original baseline', baseline=True)
            except CompileFailure as original:
                return original.details
        return None


async def try_queue(compiler, graph, module, source, *, first=(), only=None):
    lines = source.splitlines(keepends=True)
    if only is not None:
        only = set(only)
    while True:
        accepted = False
        entries = [entry for entry in header_imports(lines)
                   if only is None or command_of(entry[1]) in only]
        queue = deque(sorted(entries, key=lambda entry: command_of(entry[1]) not in first))
        while queue:
            index, match, depth, module_mode = queue.popleft()
            if depth or '/-' in lines[index][match.start('command'):match.end('command')]:
                continue
            existing = {command_of(m) for i, m, _, _ in header_imports(lines) if i != index}
            replacements = [command for command in dict.fromkeys(graph.children(match, module_mode))
                            if command not in existing]
            for trial in ([], replacements) if replacements else ([],):
                new_lines = rewrite_line(lines[index], match, trial)
                candidate = lines[:index] + new_lines + lines[index + 1:]
                if candidate == lines or (await compiler.compile(module, ''.join(candidate))).returncode:
                    continue
                lines = candidate
                accepted = True
                delta = len(new_lines) - 1
                queue = deque((i + delta if i > index else i, m, d, s) for i, m, d, s in queue)
                if trial:
                    if only is not None:
                        only.update(trial)
                    inserted = [entry for entry in header_imports(lines)
                                if index <= entry[0] < index + len(new_lines)]
                    queue.extend(inserted)
                break
        if not accepted:
            return ''.join(lines)


async def minimize(compiler, graph, module, source, *, first=(), only=None):
    if only is not None:
        return await try_queue(compiler, graph, module, source, first=first, only=only)
    if first:
        source = await try_queue(compiler, graph, module, source, first=first, only=first)
    for command in ('#min_imports', '#norm_imports'):
        candidate = await compiler.suggestion(module, source, command)
        if (candidate is not None and commands(candidate) != commands(source)
                and (await compiler.compile(module, candidate)).returncode == 0):
            print(f'{module}: accepted {command}', file=sys.stderr)
            if command == '#min_imports':
                return candidate
            source = candidate
    print(f'{module}: using the compile-tested queue', file=sys.stderr)
    return await try_queue(compiler, graph, module, source)


def add_imports(source, additions):
    lines = source.splitlines(keepends=True)
    index, match, _, _ = imports_of(source)[0]
    start = match.start('command')
    prefix = lines[index][:start]
    newline = '\r\n' if '\r\n' in source else '\n'
    inserted = [item + newline for item in additions]
    if prefix.strip():
        # The import may start immediately after the close of a block comment.
        inserted[0] = prefix + inserted[0]
        lines[index] = lines[index][start:]
    lines[index:index] = inserted
    return ''.join(lines)


def catalog(compiler, targets):
    root = compiler.root
    libraries = compiler.config.get('lean_lib', [])
    library_roots = {library['name'] for library in libraries}
    source_dirs = [root / library.get('srcDir', '.') for library in libraries]
    source_dirs = sorted(set([*source_dirs, root]), key=lambda directory: -len(directory.parts))

    def name(path):
        base = next(directory for directory in source_dirs if path.is_relative_to(directory))
        return '.'.join(path.relative_to(base).with_suffix('').parts)

    paths = {}
    if libraries:
        for library in libraries:
            base = root / library.get('srcDir', '.')
            entry = base.joinpath(*library['name'].split('.'))
            files = [entry.with_suffix('.lean'), *entry.rglob('*.lean')]
            paths.update((name(path), path) for path in files if path.is_file())
    else:
        paths = {name(path): path for path in root.glob('*.lean')}
    selected = set()
    for path in targets:
        path = path.resolve()
        if path.suffix != '.lean' or not path.is_relative_to(root) or not path.is_file():
            raise ValueError(f'Expected a Lean file under {root}: {path}')
        selected.add(name(path))
        paths[name(path)] = path
    return paths, selected, library_roots


async def stage_module(compiler, graph, name, original, before, additions, selected, affected, is_root,
                       original_baseline, saved=None, *, recheck=False):
    baseline = original
    if selected or additions:
        baseline = remove_detector_markers(original)
        before = baseline if before == original else remove_detector_markers(before)
    after = before
    checked = False
    try:
        if saved is not None:
            if digest(before) != saved['before']:
                raise ValueError(f'{name}: forwarded imports changed since the checkpoint was created')
            after = saved.get('after', original)
        elif selected or (additions and not is_root):
            await require_compiles(compiler, name, before if affected else original, 'baseline')
            checked = True
            only = None if selected else additions
            after = await minimize(compiler, graph, name, before, first=additions, only=only)
        build = affected or recheck or after != baseline
        if saved is not None and build != saved['build']:
            raise ValueError(f'{name}: rebuild requirements changed since the checkpoint was created')
        if build:
            await require_compiles(compiler, name, after, 'batch validation', build=True)
    except CompileFailure as error:
        if checked or saved is not None:
            raise
        details = await original_baseline.failure(name, error, affected)
        if details is None:
            raise
        raise PreexistingFailure(details) from error
    if saved is not None:
        print(f'Checkpoint recovered {name}', file=sys.stderr)
    return before, after, build


def scheduling_dependencies(dependencies, registered, history):
    order = {name: dependencies[name] & registered for name in sorted(registered)}
    historical_imports = {name: set().union(*(imported_modules(header) for header in headers)) & registered
                          for name, headers in history.items()}
    for name, imports in order.items():
        candidates = set().union(*(historical_imports[dep] for dep in imports & historical_imports.keys()))
        for candidate in sorted(candidates - imports):
            # A recovered forward can refer to a module outside the current dependency chain.
            # Wait for it unless the current imports run in the opposite direction.
            visited = set()
            pending = [candidate]
            while pending and name not in visited:
                module = pending.pop()
                if module not in visited:
                    visited.add(module)
                    pending.extend(order[module] - visited)
            if name not in visited:
                imports.add(candidate)
    return order


def forward_imports(graph, source, headers, excluded):
    additions = set()
    for dependency in sorted(imported_modules(source) & headers.keys()):
        for previous in headers[dependency]:
            extra = graph.additions(source, dependency, previous, excluded)
            if extra:
                source = add_imports(source, extra)
                additions.update(extra)
    return source, additions


async def batch(compiler, targets, jobs, save_files, accept_edit=None):
    paths, selected, library_roots = catalog(compiler, targets)
    originals = {name: read_source(path) for name, path in paths.items()}
    progress = Checkpoint(compiler, paths, originals, selected, accept_edit) if save_files else None
    if progress is not None:
        originals = progress.originals
    recheck = set(progress.state['recheck']) if progress is not None else set()
    deleted = progress.state['deleted'] if progress is not None else {}
    imports = {name: imported_modules(source) for name, source in originals.items()}
    dependencies = {name: imported & paths.keys() for name, imported in imports.items()}
    # Check registered consumers, including those which use an import only through a re-export.
    registered = set()
    pending = list(library_roots & paths.keys()) or list(paths)
    while pending:
        name = pending.pop()
        if name not in registered:
            registered.add(name)
            pending.extend(dependencies[name])
    registered.update(selected | recheck)

    roots = [Path(path) for path in compiler.env.get('LEAN_SRC_PATH', '').split(os.pathsep) if path]
    if sysroot := compiler.env.get('LEAN_SYSROOT'):
        roots.append(Path(sysroot) / 'src/lean')
    graph = ImportGraph(dict(originals), roots)
    rebuilt = set()
    failures = progress.failures if progress is not None else {}
    blocked = {}
    changes = {}
    history = progress.state['forwarding'] if progress is not None else {}
    previous_headers = {name: list(headers) for name, headers in history.items()}
    ordering = scheduling_dependencies(dependencies, registered, history)
    original_baseline = OriginalBaseline(compiler, originals, dependencies, ordering, rebuilt, roots, history, deleted)
    order = TopologicalSorter(ordering)
    order.prepare()
    # Complete each namespace overlay before any concurrent reader can see it.
    compiler.prepare_artifacts(registered)
    if progress is not None and progress.needs_flush:
        progress.flush()
    ready = deque()
    running = {}
    unfinished = set(registered)

    def release(name):
        order.done(name)
        unfinished.remove(name)

    try:
        while order.is_active():
            ready.extend(sorted(order.get_ready()))
            while ready and len(running) < jobs:
                name = ready.popleft()
                blockers = dependencies[name] & failures.keys()
                for dependency in dependencies[name] & blocked.keys():
                    blockers.update(blocked[dependency])
                if blockers:
                    blocked[name] = blockers
                affected = bool(dependencies[name] & rebuilt)
                if name in failures or blockers or (name not in selected and name not in recheck and not affected):
                    release(name)
                    ready.extend(sorted(order.get_ready()))
                    continue
                missing = sorted(deleted[dependency] for dependency in imports[name] & deleted.keys())
                if missing:
                    failures[name] = f"{paths[name].relative_to(compiler.root)} imports deleted file {', '.join(missing)}"
                    progress.flush()
                    release(name)
                    ready.extend(sorted(order.get_ready()))
                    continue
                original = originals[name]
                excluded = unfinished | failures.keys() | blocked.keys() | deleted.keys()
                before, additions = forward_imports(graph, original, previous_headers, excluded)
                task = asyncio.create_task(stage_module(compiler, graph, name, original, before, additions,
                                                        name in selected, affected, name in library_roots,
                                                        original_baseline,
                                                        progress.completed.get(name) if progress else None,
                                                        recheck=name in recheck))
                running[task] = name
            if not running:
                continue
            finished, _ = await asyncio.wait(running, return_when=asyncio.FIRST_COMPLETED)
            for task in sorted(finished, key=running.__getitem__):
                name = running.pop(task)
                try:
                    before, after, build = task.result()
                except PreexistingFailure as error:
                    failures[name] = str(error)
                    if progress is not None:
                        progress.flush()
                    release(name)
                    continue
                if progress is not None:
                    progress.save(name, paths[name], originals[name], before, after, build)
                if build:
                    compiler.publish_artifact(name)
                    rebuilt.add(name)
                graph.sources[name] = after
                if after != originals[name]:
                    changes[paths[name].relative_to(compiler.root)] = originals[name], after
                if commands(after) != commands(before):
                    previous_headers.setdefault(name, []).append(before)
                release(name)
    finally:
        for task in running:
            task.cancel()
        await asyncio.gather(*running, return_exceptions=True)
    expected = graph.sources if progress else originals
    for name in paths.keys() if progress else registered:
        if read_source(paths[name]) != expected[name]:
            raise ValueError(f'{paths[name]} changed during the run')
    print(f'Validated {len(rebuilt)} modules in the staged batch', file=sys.stderr)
    print(f'Peak concurrent Lean commands: {compiler.peak_processes}', file=sys.stderr)
    if failures:
        print(f'Pre-existing compile failures ({len(failures)})', file=sys.stderr)
        for name, details in sorted(failures.items()):
            path = paths[name].relative_to(compiler.root)
            print(f'  {path}\n{details}', file=sys.stderr)
    if blocked:
        print(f'Downstream files blocked by pre-existing failures ({len(blocked)})', file=sys.stderr)
        for name, blockers in sorted(blocked.items()):
            path = paths[name].relative_to(compiler.root)
            causes = ', '.join(str(paths[cause].relative_to(compiler.root)) for cause in sorted(blockers))
            print(f'  {path}: depends on {causes}', file=sys.stderr)
    if progress is not None:
        progress.finish()
    return changes


def resume_targets(root):
    progress = root / PROGRESS_PATH
    if not progress.is_file() or progress.resolve() != progress:
        raise ValueError(f'No regular checkpoint at {progress}')
    try:
        settings = json.loads(read_source(progress))['settings']
        targets = [root / settings['files'][name] for name in settings['selected']]
    except (KeyError, TypeError) as error:
        raise ValueError(f'Invalid checkpoint in {progress}') from error
    if any(not path.resolve().is_relative_to(root) for path in targets):
        raise ValueError(f'Invalid target in {progress}')
    return [path for path in targets if path.is_file()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, help='maximum concurrent Lean commands (default: 1)')
    parser.add_argument('--patch', action='store_true', help='print a validated patch instead of saving files')
    parser.add_argument('--resume', action='store_true', help='use the target list from the pending checkpoint')
    parser.add_argument('--accept-baseline-edit', type=Path, metavar='FILE',
                        help='on resume, accept a source edit to an unprocessed file with no importers')
    parser.add_argument('files', nargs='*', type=Path, help='Lean files relative to the Lake root')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.patch and args.accept_baseline_edit:
        parser.error('--accept-baseline-edit requires an in-place run')
    if args.resume and (args.files or args.patch):
        parser.error('--resume takes no target files and requires an in-place run')
    if not args.resume and not args.files:
        parser.error('give one or more target files or use --resume')
    accept_edit = args.accept_baseline_edit.resolve() if args.accept_baseline_edit else None
    root = Path.cwd()
    try:
        with checkout_lock(root):
            progress_path = root / PROGRESS_PATH
            if args.patch and (progress_path.exists() or progress_path.is_symlink()):
                raise ValueError(f'An in-place run is pending. Resume from {progress_path} first.')
            targets = resume_targets(root) if args.resume else args.files
            with tempfile.TemporaryDirectory(prefix='lean-imports-') as directory:
                compiler = Compiler(root, Path(directory), args.jobs)
                changes = asyncio.run(batch(compiler, targets, args.jobs, save_files=not args.patch,
                                            accept_edit=accept_edit))
            if args.patch:
                for path, (source, candidate) in sorted(changes.items()):
                    for line in difflib.unified_diff(source.splitlines(keepends=True),
                            candidate.splitlines(keepends=True), f'a/{path}', f'b/{path}'):
                        sys.stdout.write(line if line.endswith('\n') else
                                         line + '\n\\ No newline at end of file\n')
    except KeyboardInterrupt:
        print('Interrupted. Rerun the same command to continue.', file=sys.stderr)
        return 130
    except (CycleError, ValueError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
