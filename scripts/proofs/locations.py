"""Join kernel fragments to source ranges produced by Lean during elaboration."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


if __package__:
    from .ranking import MIN_DECLARATIONS, rank_groups, read_steps
else:
    from ranking import MIN_DECLARATIONS, rank_groups, read_steps


HERE = Path(__file__).resolve().parent


def build_plugin(scratch, root):
    """Use the checkout's compiler and C toolchain. Keep all outputs in scratch."""
    env = dict(os.environ, LEAN_PATH=str(scratch))
    modules = ("ProofTerms", "ProofSteps", "ProofLocations")
    for module in modules:
        subprocess.run(["lean", "-R", str(HERE), "-c", str(scratch / f"{module}.c"),
                        "-o", str(scratch / f"{module}.olean"), str(HERE / f"{module}.lean")],
                       cwd=root, env=env, check=True)
    plugin = scratch / "ProofLocations.so"
    subprocess.run(["leanc", "-DLEAN_EXPORTING", "-O2", "-fPIC", "-shared", "-o", str(plugin),
                    *(str(scratch / f"{m}.c") for m in modules)], cwd=root, check=True)
    return plugin


def run_replay(root, env, plugin, output, module, source):
    command = ["lean", "-j2", "--plugin=" + str(plugin)]
    setup = root / ".lake/build/ir" / Path(*module.split(".")).with_suffix(".setup.json")
    if source.parts[0] == "tests":
        command.extend(["-R", "tests"])
    def run(config):
        options = ["--setup=" + str(config)] if config else []
        return subprocess.run([*command, *options, str(source)], cwd=root,
                              env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    result = run(setup if setup.is_file() else None)
    if result.returncode and setup.is_file() and "missing data file for module" in result.stdout:
        # Restored Lake traces can retain an older list of module artifact parts.
        # Keep the module's options and let Lean resolve its imports on LEAN_PATH.
        config = json.loads(setup.read_text())
        config["importArts"] = {}
        refreshed = output.with_suffix(".setup.json")
        refreshed.write_text(json.dumps(config))
        result = run(refreshed)
    if result.returncode or not output.exists():
        raise RuntimeError(result.stdout[-500:] or f"Lean exited with status {result.returncode}")


def replay(root, env, plugin, output, module, source, targets, step_names=None):
    Path(str(output) + ".targets").write_text(json.dumps(list(targets.items())))
    env = {**env, "PROOF_MAP_SPANS": str(output)}
    if step_names:
        steps = output.with_suffix(".steps")
        Path(str(steps) + ".names").write_text(json.dumps(step_names))
        env["PROOF_MAP_STEPS"] = str(steps)
    run_replay(root, env, plugin, output, module, source)
    locations = defaultdict(set)
    with output.open() as stream:
        for name, (kind, (span, anchors)) in map(json.loads, stream):
            for anchor, detail in anchors:
                locations[name, anchor, detail].add((*span, kind))
    return locations


def smallest_spans(spans):
    # Term-info wrappers and tactic sequences can report the same occurrence.
    # Prefer a written term on ties and discard enclosing spans for that occurrence.
    ranges = {}
    for *coords, kind in spans:
        r = tuple(coords)
        if kind == "expression" or r not in ranges:
            ranges[r] = kind
    return [[*r, ranges[r]] for r in sorted(ranges)
            if not any(r != q and r[:2] <= q[:2] and q[2:] <= r[2:] for q in ranges)]


def match_shapes(members, detail):
    """Return compatible kernel shapes and whether this replay resolves the shape."""
    if len(members) == 1:
        return list(members), True
    if detail is not None:
        matches = [shape for shape, keys in members.items() if detail in keys or None in keys]
        if matches:
            return matches, len(matches) == 1 and detail in members[matches[0]]
    return list(members), False


def locate(root, modules, files, declarations, groups, kernel_keys, jobs):
    step_targets = defaultdict(set)
    step_events = {}
    requests = defaultdict(dict)
    sites = defaultdict(dict)
    for group in groups:
        for site in group["sites"]:
            sites[site[0]][group["term"]] = site
            if len(group["sites"]) >= MIN_DECLARATIONS:
                d = declarations[site[0]]
                step_targets[d["file"]].add(d["name"])
    members = {}
    for ident, selected in sites.items():
        d = declarations[ident]
        f, name = d["file"], d["name"]
        keys = {base: shapes for base, shapes in kernel_keys[ident].items()
                if selected.keys() & shapes.keys()}
        requests[f][name] = [(base, len(shapes) > 1) for base, shapes in keys.items()]
        members[f, name] = (keys, selected)
    if not requests:
        return
    env_bytes = subprocess.check_output(["lake", "env", "env", "-0"], cwd=root)
    env = dict(os.fsdecode(item).split("=", 1) for item in env_bytes.split(b"\0") if item)
    module_names = {f: name for name, (f, _) in modules.items()}
    with tempfile.TemporaryDirectory(prefix="proof-map-locations-") as tmp:
        scratch = Path(tmp)
        plugin = build_plugin(scratch, root)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = {}
            for f, names in requests.items():
                future = pool.submit(replay, root, env, plugin, scratch / str(f), module_names[f],
                                     Path(files[f]["path"]), names, sorted(step_targets[f]))
                tasks[future] = f
            for n, future in enumerate(as_completed(tasks), 1):
                f = tasks[future]
                try:
                    results = future.result()
                except (RuntimeError, OSError, ValueError) as error:
                    files[f]["locationError"] = str(error)
                else:
                    if step_targets[f]:
                        step_events[f] = read_steps(scratch / f"{f}.steps")
                    for (name, anchor, detail), spans in results.items():
                        keys, selected = members[f, name]
                        shapes, resolved = match_shapes(keys[anchor], detail)
                        for shape in shapes:
                            if shape in selected:
                                selected[shape][1 if resolved else 4].extend(spans)
                if n % 25 == 0 or n == len(tasks):
                    print(f"Source locations: {n}/{len(tasks)} modules", file=sys.stderr, flush=True)
    for group in groups:
        for site in group["sites"]:
            site[1] = smallest_spans(site[1])
            site[4] = [r for r in smallest_spans(site[4])
                       if not any(r[:2] <= q[:2] and q[2:4] <= r[2:4] for q in site[1])]
    rank_groups(groups, declarations, files, step_events)
