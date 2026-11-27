import asyncio
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts.imports.minimize_imports import Compiler


REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / 'scripts/imports/minimize_imports.py'


class MinimizerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        env = subprocess.check_output(['lake', 'env'], cwd=REPO, text=True)
        cls.env = dict(os.environ)
        for line in env.splitlines():
            key, _, value = line.partition('=')
            if key in {'LEAN_PATH', 'LEAN_SRC_PATH'}:
                cls.env[key] = value

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.environment = dict(self.env, LEAN_PATH=os.pathsep.join([str(self.root), self.env['LEAN_PATH']]))
        (self.root / 'lean-toolchain').write_bytes((REPO / 'lean-toolchain').read_bytes())
        (self.root / 'lakefile.toml').write_text('name = "Fixture"\n')
        self.progress = self.root / 'scripts/imports/.minimize-imports-progress.json'

    def minimize(self, *args, patch_only=True, answer=''):
        mode = ['--patch'] if patch_only else []
        return subprocess.run(['python3', '-B', str(SCRIPT), *mode, *args], cwd=self.root,
                              env=self.environment, input=answer, capture_output=True, text=True, timeout=90)

    def interrupt(self, hook, *args, answer=''):
        command = f'''\
import os
import sys
sys.path.insert(0, {str(REPO)!r})
from scripts.imports import minimize_imports as script
{hook}
sys.argv[0] = {str(SCRIPT)!r}
sys.exit(script.main())
'''
        return subprocess.run(['python3', '-B', '-c', command, *args], cwd=self.root,
                              env=dict(self.environment, TMPDIR=str(self.root)),
                              input=answer, capture_output=True, text=True, timeout=90)

    def write(self, module, source, build=False):
        path = self.root / f'{module}.lean'
        path.write_text(source)
        if build:
            result = subprocess.run(['lean', '--threads=1', '-o', f'{module}.olean', f'{module}.lean'],
                                    cwd=self.root, env=self.environment, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return path

    def test_uses_clean_min_imports_suggestion(self):
        (self.root / 'lakefile.toml').write_text(
            'name = "Fixture"\n[leanOptions]\nlinter.unusedSimpArgs = false\n')
        source = 'module\n\npublic import Std.Data.HashMap\n\npublic def answer : Nat := 42\n'
        target = self.root / 'Example.lean'
        target.write_text(source)
        result = self.minimize('Example.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('accepted #min_imports', result.stderr)
        self.assertIn('-public import Std.Data.HashMap', result.stdout)
        self.assertNotIn('+meta import ImportGraph', result.stdout)
        self.assertEqual(target.read_text(), source)

    def test_saves_file_and_removes_checkpoint_on_success(self):
        source = 'module\npublic import Std.Data.HashMap\npublic def answer : Nat := 42\n'
        target = self.write('Example', source)
        result = self.minimize('Example.lean', patch_only=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn('import Std.Data.HashMap', target.read_text())
        self.assertEqual(result.stdout, '')
        self.assertFalse(self.progress.exists())

    def test_resumes_after_saving_dependency_and_preserves_intervening_edit(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        base_source = 'module\npublic import Leaf\npublic def base : Nat := 0\n'
        other_source = 'module\npublic import Std.Data.HashMap\npublic def other := 1\n'
        base = self.write('Base', base_source)
        other = self.write('Other', other_source)
        source = 'module\nimport Base\n#check needed\n'
        consumer = self.write('Consumer', source)
        files = ('--jobs', '2', 'Base.lean', 'Other.lean')
        interrupted = self.interrupt('''\
publish_artifact = script.Compiler.publish_artifact
def interrupt_at_base(compiler, module):
    if module == 'Base':
        raise KeyboardInterrupt()
    return publish_artifact(compiler, module)
script.Compiler.publish_artifact = interrupt_at_base
''', *files)
        self.assertNotEqual(interrupted.returncode, 0, interrupted.stderr)
        self.assertTrue(self.progress.exists())
        saved = base.read_text()
        self.assertNotIn('import Leaf', saved)
        self.assertEqual(consumer.read_text(), source)

        human_edit = saved + '\n-- A later edit.\n'
        base.write_text(human_edit)
        rejected = self.minimize(*files, patch_only=False)
        self.assertNotEqual(rejected.returncode, 0, rejected.stderr)
        self.assertIn('Base.lean', rejected.stderr)
        self.assertEqual(base.read_text(), human_edit)
        self.assertTrue(self.progress.exists())

        base.write_text(base_source)
        rejected = self.minimize(*files, patch_only=False)
        self.assertNotEqual(rejected.returncode, 0, rejected.stderr)
        self.assertEqual(base.read_text(), base_source)

        base.write_text(saved)
        resumed = self.minimize(*files, patch_only=False)
        self.assertEqual(resumed.returncode, 0, resumed.stderr)
        self.assertIn('recovered Base', resumed.stderr)
        self.assertNotIn('import Std.Data.HashMap', other.read_text())
        self.assertEqual(base.read_text(), saved)
        self.assertIn('import Leaf', consumer.read_text())
        self.assertFalse(self.progress.exists())

        resumed_sources = [path.read_bytes() for path in (base, other, consumer)]
        for path, original in [(base, base_source), (other, other_source), (consumer, source)]:
            path.write_text(original)
        uninterrupted = self.minimize(*files, patch_only=False)
        self.assertEqual(uninterrupted.returncode, 0, uninterrupted.stderr)
        self.assertEqual([path.read_bytes() for path in (base, other, consumer)], resumed_sources)

    def test_recovers_a_journaled_write_after_abrupt_exit(self):
        source = 'module\npublic import Std.Data.HashMap\npublic def answer : Nat := 42\n'
        target = self.write('Example', source)
        interrupted = self.interrupt('''\
atomic_write = script.atomic_write
def interrupt_before_source_write(path, *args, **kwargs):
    if path.name == 'Example.lean':
        os._exit(77)
    return atomic_write(path, *args, **kwargs)
script.atomic_write = interrupt_before_source_write
''', 'Example.lean')
        self.assertEqual(interrupted.returncode, 77, interrupted.stderr)
        self.assertEqual(target.read_text(), source)
        self.assertTrue(self.progress.exists())
        resumed = self.minimize('Example.lean', patch_only=False)
        self.assertEqual(resumed.returncode, 0, resumed.stderr)
        self.assertIn('recovered Example', resumed.stderr)
        self.assertNotIn('import Std.Data.HashMap', target.read_text())
        self.assertFalse(self.progress.exists())

    def test_confirmed_resume_preserves_edits_deletions_and_pending_forwards(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        base = self.write('ABase', 'module\npublic import Leaf\npublic def base := 0\n')
        self.write('AOther', 'module\npublic import Std.Data.HashMap\npublic def other := 1\n')
        bridge = self.write('Bridge', 'module\npublic import ABase\npublic def bridge := 0\n')
        bridge_user = self.write('ZBridgeUser', 'module\nimport Bridge\n#check needed\n#check bridge\n')
        source = 'module\nimport ABase\n#check needed\n#check base\n'
        consumer = self.write('Consumer', source)
        deleted = self.write('Deleted', 'module\npublic def gone := 0\n', build=True)
        deleted_input = 'module\nimport Deleted\n#check gone\n'
        deleted_user = self.write('ZDeletedUser', deleted_input)
        files = ('ABase.lean', 'AOther.lean', 'Bridge.lean', 'Consumer.lean', 'Deleted.lean',
                 'ZBridgeUser.lean', 'ZDeletedUser.lean')
        pause = self.interrupt('''\
stage = script.stage_module
async def stop(compiler, graph, name, *args, **kwargs):
    if name == 'Consumer':
        os._exit(77)
    return await stage(compiler, graph, name, *args, **kwargs)
script.stage_module = stop
''', *files)
        self.assertEqual(pause.returncode, 77, pause.stderr)
        self.assertNotIn('import Leaf', base.read_text())
        self.assertNotIn('import ABase', bridge.read_text())
        state = json.loads(self.progress.read_text())
        state['settings']['version'] = 2
        state['settings']['configuration'][str(SCRIPT)] = (
            'fb414bafbe14d399c2d80740a3de7af7aa6341e2dadbcb6841777d1ee12fa999')
        for key in ('recheck', 'forwarding', 'deleted'):
            state.pop(key, None)
        self.progress.write_text(json.dumps(state))
        checkpoint = self.progress.read_bytes()
        user_base = base.read_text().replace(':= 0', ':= 9')
        base.write_text(user_base)
        consumer.write_text(source + '-- My note.\n')
        deleted.unlink()

        declined = self.minimize('--resume', patch_only=False, answer='n\n')
        self.assertNotEqual(declined.returncode, 0, declined.stderr)
        self.assertIn('ABase.lean changed since', declined.stderr)
        self.assertIn('Deleted.lean', declined.stderr)
        self.assertIn('Resume using the current files? [y/N]', declined.stderr)
        self.assertEqual(self.progress.read_bytes(), checkpoint)
        self.assertEqual(base.read_text(), user_base)

        approved = self.interrupt('''\
flush = script.Checkpoint.flush
def stop(progress):
    flush(progress)
    os._exit(78)
script.Checkpoint.flush = stop
''', '--resume', answer='y\n')
        self.assertEqual(approved.returncode, 78, approved.stderr)
        self.assertFalse(deleted.exists())
        self.assertEqual(base.read_text(), user_base)

        resumed = self.minimize('--resume', patch_only=False)
        self.assertEqual(resumed.returncode, 0, resumed.stderr)
        self.assertNotIn('Resume using the current files?', resumed.stderr)
        self.assertIn('Checkpoint recovered AOther', resumed.stderr)
        self.assertIn('import Leaf', consumer.read_text())
        self.assertIn('import Leaf', bridge_user.read_text())
        self.assertIn('-- My note.', consumer.read_text())
        self.assertEqual(base.read_text(), user_base)
        self.assertEqual(deleted_user.read_text(), deleted_input)
        self.assertIn('imports deleted file Deleted.lean', resumed.stderr)
        self.assertFalse(self.progress.exists())

    def test_suggestion_drops_marker_before_formatting_removed_import(self):
        source = 'module\n\npublic import Std.Data.HashMap --inefficient import\n\npublic def answer := 42\n'
        target = self.write('Example', source)
        result = self.minimize('Example.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('accepted #min_imports', result.stderr)
        applied = subprocess.run(['git', 'apply', '-'], cwd=self.root, text=True,
                                 input=result.stdout, capture_output=True)
        self.assertEqual(applied.returncode, 0, applied.stderr)
        self.assertEqual([line for line in target.read_text().splitlines() if line],
                         ['module', 'public def answer := 42'])

    def test_marker_only_patch_keeps_human_comment_and_skips_consumer_build(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        source = 'import Leaf -- Provides needed. -- inefficient import\n\n#check needed\n'
        target = self.write('Example', source)
        self.write('BrokenConsumer', 'module\nimport Example\n#check nonexistent\n')
        result = self.minimize('Example.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('+import Leaf -- Provides needed.\n', result.stdout)
        self.assertIn('Validated 0 modules', result.stderr)
        self.assertEqual(target.read_text(), source)

    def test_queue_expands_and_then_checks_the_new_import(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        self.write('Wrapper', 'module\npublic import Leaf\npublic def unused : Nat := 0\n', build=True)
        source = 'import Wrapper\n\n#check needed\n'
        target = self.write('Example', source)
        result = self.minimize('Example.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('-import Wrapper\n+import Leaf\n', result.stdout)
        self.assertEqual(target.read_text(), source)

    def test_preserves_a_dependency_through_two_downstream_files(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        self.write('Base', 'module\npublic import Leaf\npublic def base : Nat := 0\n')
        self.write('Middle', 'module\npublic import Base\npublic def middle : Nat := 1\n')
        user = self.write('Consumer', 'module\nimport Middle\n#check needed\n')
        result = self.minimize('Base.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('+++ b/Base.lean', result.stdout)
        self.assertNotIn('+++ b/Middle.lean', result.stdout)
        self.assertIn('+++ b/Consumer.lean', result.stdout)
        self.assertIn('+import Leaf', result.stdout)
        self.assertEqual(user.read_text(), 'module\nimport Middle\n#check needed\n')

    def test_parallel_branches_join_with_the_same_patch_as_serial(self):
        self.write('LeftLeaf', 'module\npublic def leftNeeded : Nat := 2\n', build=True)
        self.write('RightLeaf', 'module\npublic def rightNeeded : Nat := 7\n', build=True)
        self.write('Left', 'module\npublic import LeftLeaf\npublic def left := 0\n')
        self.write('Right', 'module\npublic import RightLeaf\npublic def right := 0\n')
        consumer = 'module\nimport Left\nimport Right\n#check leftNeeded + rightNeeded\n'
        target = self.write('Consumer', consumer)
        files = ('Left.lean', 'Right.lean')

        serial = self.minimize('--jobs', '1', *files)
        parallel = self.minimize('--jobs', '2', *files)
        self.assertEqual(serial.returncode, 0, serial.stderr)
        self.assertEqual(parallel.returncode, 0, parallel.stderr)
        self.assertIn('Peak concurrent Lean commands: 1', serial.stderr)
        self.assertIn('Peak concurrent Lean commands: 2', parallel.stderr)
        self.assertEqual(serial.stdout, parallel.stdout)
        self.assertIn('+import LeftLeaf', parallel.stdout)
        self.assertIn('+import RightLeaf', parallel.stdout)
        self.assertEqual(target.read_text(), consumer)

    def test_a_task_limit_retry_resumes_parallel_work(self):
        with patch.dict(os.environ, self.environment):
            compiler = Compiler(self.root, self.root / 'scratch', 2)
        attempts = []

        async def run_lean(args, *, baseline=False):
            attempts.append(args[0])
            if attempts == ['retry']:
                return subprocess.CompletedProcess(args, 1, '', 'failed to create thread')
            await asyncio.sleep(0)
            return subprocess.CompletedProcess(args, 0, '', '')

        async def check():
            await compiler.lean(['retry'])
            first = asyncio.Event()
            second = asyncio.Event()

            async def overlap(args, *, baseline=False):
                started, other = (first, second) if args[0] == 'left' else (second, first)
                started.set()
                await other.wait()
                return subprocess.CompletedProcess(args, 0, '', '')

            self.assertEqual(attempts, ['retry', 'retry'])
            with patch.object(compiler, 'run_lean', side_effect=overlap):
                await asyncio.wait_for(asyncio.gather(compiler.lean(['left']), compiler.lean(['right'])),
                                       timeout=2)

        with patch.object(compiler, 'run_lean', side_effect=run_lean):
            asyncio.run(check())

    def test_replaces_a_forwarded_umbrella_with_a_direct_dependency(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        self.write('Wrapper', 'module\npublic import Leaf\npublic def unused : Nat := 0\n', build=True)
        self.write('Base', 'module\npublic import Wrapper\npublic def base : Nat := 0\n')
        self.write('Consumer', 'module\nimport Base\n#check needed\n')
        result = self.minimize('Base.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('+import Leaf', result.stdout)
        self.assertNotIn('+import Wrapper', result.stdout)

    def test_uses_configured_library_roots_to_find_consumers(self):
        (self.root / 'lakefile.toml').write_text('name = "Fixture"\n[[lean_lib]]\nname = "Library"\n')
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        (self.root / 'Library').mkdir()
        self.write('Library/Sibling', 'module\npublic def sibling := 2\n', build=True)
        (self.root / 'Library/Base.lean').write_text('module\npublic import Leaf\npublic def base := 0\n')
        self.write('Library', 'module\npublic import Library.Base\nimport Library.Sibling\n'
                   '#check needed\n#check sibling\n')
        self.write('BrokenDraft', 'module\nimport Library.Base\n#check nonexistent\n')
        (self.root / 'Library/BrokenDraft.lean').write_text(
            'module\nimport Library.Base\n#check nonexistent\n')
        result = self.minimize('Library/Base.lean')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('+++ b/Library.lean', result.stdout)
        self.assertIn('+public import Leaf', result.stdout)

    def test_preexisting_failure_skips_consumers_and_finishes_independent_branch(self):
        base = self.write('Base', 'module\npublic import Std.Data.HashMap\npublic def base := 0\n')
        broken = self.write('Broken', 'module\nimport Missing -- inefficient import\n')
        consumer = self.write('Consumer', 'module\nimport Broken\n')
        original = [path.read_bytes() for path in (broken, consumer)]

        result = self.minimize('--jobs', '2', 'Base.lean', 'Broken.lean', 'Consumer.lean', patch_only=False)

        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn('import Std.Data.HashMap', base.read_text())
        self.assertEqual([path.read_bytes() for path in (broken, consumer)], original)
        self.assertIn('Broken.lean', result.stderr)
        self.assertIn('Missing', result.stderr)
        self.assertIn('Consumer.lean: depends on Broken.lean', result.stderr)
        self.assertFalse(self.progress.exists())

    def test_preexisting_consumer_failure_is_checked_against_original_sources(self):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        self.write('Base', 'module\npublic import Leaf\npublic def base := 0\n')
        source = 'module\nimport Base\n' + '#check needed\n' * 9 + '#check nonexistent\n'
        consumer = self.write('Consumer', source)

        result = self.minimize('Base.lean')

        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('+++ b/Base.lean', result.stdout)
        self.assertNotIn('Consumer.lean', result.stdout)
        self.assertIn('nonexistent', result.stderr)
        self.assertEqual(consumer.read_text(), source)

    def prepare_baseline_resume(self, consumer_body):
        self.write('Leaf', 'module\npublic def needed : Nat := 7\n', build=True)
        base = self.write('Base', 'module\npublic import Leaf\npublic def base := 0\n')
        middle = self.write('Middle', 'module\npublic import Base\npublic def middle : Nat := needed\n')
        consumer = self.write('Consumer', 'module\nimport Middle\n' + consumer_body)
        # A previous pass lost a public re-export before either downstream file ran.
        stop_before = '''
stage = script.stage_module
async def stop(compiler, graph, name, *args, **kwargs):
    if name == stopped:
        os._exit(77)
    return await stage(compiler, graph, name, *args, **kwargs)
script.stage_module = stop
'''
        files = ('Base.lean', 'Middle.lean', 'Consumer.lean')
        first = self.interrupt("stopped = 'Middle'\n" + stop_before, *files)
        self.assertEqual(first.returncode, 77, first.stderr)
        self.assertNotIn('import Leaf', base.read_text())
        base.write_text(base.read_text().replace(':= 0', ':= 5'))
        second = self.interrupt("stopped = 'Consumer'\n" + stop_before, '--resume', answer='y\n')
        self.assertEqual(second.returncode, 77, second.stderr)
        self.assertIn('import Leaf', middle.read_text())
        self.assertNotIn('public import Leaf', middle.read_text())
        state = json.loads(self.progress.read_text())
        self.assertIn('Base', state['forwarding'])
        state['settings']['version'] = 3
        state['settings']['configuration'][str(SCRIPT)] = (
            '9ce1fc5524d409e39dfd21eefcc9fb78db1e780884cd2dbe779c021e5413fde5')
        self.progress.write_text(json.dumps(state))
        return base, consumer

    def test_reconciled_baseline_retains_public_imports_for_existing_failure(self):
        base, consumer = self.prepare_baseline_resume('#check nonexistent\n')
        original = consumer.read_bytes()

        result = self.minimize('--resume', patch_only=False)

        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('Pre-existing compile failures (1)', result.stderr)
        self.assertIn('nonexistent', result.stderr)
        self.assertIn(':= 5', base.read_text())
        self.assertEqual(consumer.read_bytes(), original)
        self.assertFalse(self.progress.exists())

    def test_reconciled_baseline_exposes_import_regression(self):
        _, consumer = self.prepare_baseline_resume('#check needed\n')
        original = consumer.read_bytes()
        suppress_forwarding = '''
stage = script.stage_module
async def stop_forwarding(compiler, graph, name, original, before, additions, *args, **kwargs):
    if name == 'Consumer':
        before, additions = original, set()
    return await stage(compiler, graph, name, original, before, additions, *args, **kwargs)
script.stage_module = stop_forwarding
'''

        result = self.interrupt(suppress_forwarding, '--resume')

        self.assertNotEqual(result.returncode, 0, result.stderr)
        self.assertIn('Consumer: baseline failed to compile', result.stderr)
        self.assertIn('needed', result.stderr)
        self.assertNotIn('could not reconstruct', result.stderr)
        self.assertEqual(consumer.read_bytes(), original)
        self.assertTrue(self.progress.exists())

    def test_new_downstream_failure_withholds_patch_and_preserves_checkpoint(self):
        base = self.write('Base', 'module\npublic import Std.Data.HashMap\npublic def base := 0\n')
        self.write('Consumer', 'module\nimport Base\n#check Std.HashMap\n')
        # Suppress forwarding to simulate a regression that the final validation must catch.
        suppress_forwarding = 'script.ImportGraph.additions = lambda *args: []'
        result = self.interrupt(suppress_forwarding, '--patch', 'Base.lean')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Consumer:', result.stderr)
        self.assertEqual(result.stdout, '')

        in_place = self.interrupt(suppress_forwarding, 'Base.lean')
        self.assertNotEqual(in_place.returncode, 0)
        self.assertIn('Consumer:', in_place.stderr)
        self.assertNotIn('import Std.Data.HashMap', base.read_text())
        self.assertTrue(self.progress.exists())

    def test_resumes_legacy_checkpoint_and_preserves_report_across_interruptions(self):
        source = 'module\npublic import Std.Data.HashMap\npublic def answer := 42\n'
        first = self.write('AFirst', source)
        broken = self.write('Broken', 'module\nimport Missing\n')
        repair = self.write('Repair', 'module\nimport OldMissing\n')
        last = self.write('ZLast', source)
        files = ('AFirst.lean', 'Broken.lean', 'Repair.lean', 'ZLast.lean')
        stop_after_save = '''\
publish = script.Compiler.publish_artifact
def stop(compiler, module, **kwargs):
    if module == 'AFirst':
        os._exit(77)
    publish(compiler, module, **kwargs)
script.Compiler.publish_artifact = stop
'''
        first_run = self.interrupt(stop_after_save, *files)
        self.assertEqual(first_run.returncode, 77, first_run.stderr)
        self.assertNotEqual(first.read_text(), source)
        state = json.loads(self.progress.read_text())
        state['settings']['version'] = 1
        state['settings']['configuration'][str(SCRIPT)] = (
            'bcb5a70d08617436a0ac4e343d37b758c18ad0cfb713af155b1c7779ab583e69')
        state.pop('failures', None)
        self.progress.write_text(json.dumps(state))
        repaired = 'module\npublic import Std.Data.HashMap\npublic def repaired := 0\n'
        repair.write_text(repaired)
        rejected = self.minimize(*files, patch_only=False)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn('Repair.lean changed since', rejected.stderr)

        stop_before_healthy = '''\
stage = script.stage_module
async def stop(compiler, graph, name, *args, **kwargs):
    if name == 'ZLast':
        os._exit(78)
    return await stage(compiler, graph, name, *args, **kwargs)
script.stage_module = stop
'''
        option = ('--accept-baseline-edit', 'Repair.lean')
        second_run = self.interrupt(stop_before_healthy, *option, *files)
        self.assertEqual(second_run.returncode, 78, second_run.stderr)
        self.assertIn('recovered AFirst', second_run.stderr)
        self.assertIn('Missing', json.loads(self.progress.read_text())['failures']['Broken'])
        self.assertNotIn('import Std.Data.HashMap', repair.read_text())

        resumed = self.minimize(*option, *files, patch_only=False)
        self.assertEqual(resumed.returncode, 0, resumed.stderr)
        self.assertIn('Broken.lean', resumed.stderr)
        self.assertIn('Missing', resumed.stderr)
        self.assertNotIn('import Std.Data.HashMap', last.read_text())
        self.assertEqual(broken.read_text(), 'module\nimport Missing\n')
        self.assertFalse(self.progress.exists())
