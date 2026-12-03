#!/usr/bin/env python3
"""Generate an offline map from Lean source and current Lake theorem artifacts."""
import argparse
import base64
from collections import defaultdict
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from locations import locate
from source_scan import scan_pairs, tactic_bodies, witness_sites


HERE = Path(__file__).resolve().parent
SUCCESS = re.compile(r"^(?:✔|ℹ|⚠)\s+\[[^\]]+\]\s+(?:Reused|Replayed|Built)\s+(\S+)\s*$", re.M)


def read_sources(root, paths):
    names = subprocess.check_output(
        ["git", "ls-files", "-co", "--exclude-standard", "-z", "--", "*.lean"], cwd=root
    )
    sources = {}
    for name in sorted(set(os.fsdecode(names).split("\0")) - {""}):
        p = Path(name)
        if paths and not any(p == path or path in p.parents for path in paths):
            continue
        if (root / p).is_file():
            sources[p] = (root / p).read_bytes()
    return sources


def area(path):
    if path.parts[0] != "Matroid":
        return path.parts[0]
    if len(path.parts) >= 4 and path.parts[1] in {"GraphTheory", "MiniTauCeti", "ForMathlib"}:
        return "/".join(path.parts[1:3])
    return path.parts[1] if len(path.parts) > 2 else "Matroid (root)"


def current_modules(root, files):
    """Lake verifies the build trace, including dependencies, even for restored artifacts."""
    modules = {}
    for f, item in enumerate(files):
        p = Path(item["path"])
        rel = p.relative_to("tests") if p.parts[0] == "tests" else p
        ilean = root / ".lake/build/lib/lean" / rel.with_suffix(".ilean")
        if not ilean.is_file() or not ilean.with_suffix(".olean").is_file():
            item["status"] = "No local build artifacts"
            continue
        index = json.loads(ilean.read_text())
        name = index["module"]
        if name != ".".join(rel.with_suffix("").parts):
            item["status"] = "Module path disagrees with build index"
            continue
        modules[name] = (f, ilean)
    if not modules:
        return {}
    targets = [f"+{m}:olean" for m in modules]
    result = subprocess.run(["lake", "-v", "--no-ansi", "--no-cache", "--no-build", "build", *targets],
                            cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    ready = modules.keys() if result.returncode == 0 else set(SUCCESS.findall(result.stdout))
    verified = {}
    for m, (f, path) in modules.items():
        if m in ready:
            verified[m] = (f, json.loads(path.read_text())["decls"])
        else:
            files[f]["status"] = "Build freshness unconfirmed"
    if modules and not verified and result.returncode:
        print(result.stdout[-1800:], file=sys.stderr)
    return verified


def term_rows(root, modules, files):
    """Import together to check direct uses across modules. Isolate incompatible imports."""
    with tempfile.TemporaryDirectory(prefix="proof-map-") as scratch:
        request = Path(scratch) / "modules.json"
        def read_batch(names):
            request.write_text(json.dumps([dict(moduleName=m, declarations=list(modules[m][1]))
                                           for m in names]))
            result = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ProofTerms.lean"),
                                     str(request)], cwd=root, capture_output=True, text=True)
            if result.returncode:
                if len(names) > 1:
                    half = len(names) // 2
                    yield from read_batch(names[:half])
                    yield from read_batch(names[half:])
                else:
                    f = files[modules[names[0]][0]]
                    f["status"] = "Term reader failed"
                    f["error"] = (result.stderr or result.stdout)[-600:]
                return
            for line in result.stdout.splitlines():
                row = json.loads(line)
                if isinstance(row, str):
                    files[modules[row][0]]["status"] = "Terms inspected"
                else:
                    row["batch"] = names[0]
                    yield row
        if modules:
            yield from read_batch(sorted(modules))


def semantic(root, files, bodies, jobs):
    modules = current_modules(root, files)
    print(f"Reading theorem terms from {len(modules)} current modules", file=sys.stderr, flush=True)
    declarations = []
    uses = []
    fragments = defaultdict(list)
    sizes = {}
    rules = {}
    by_name = {}
    kernel_keys = []
    for row in term_rows(root, modules, files):
        f, ranges = modules[row["module"]]
        name = row["name"]
        start, _, end, end_column, *_ = ranges[name]
        ident = len(declarations)
        by_name[row["batch"], row["module"], name] = ident
        declarations.append(dict(file=f, name=name, start=start+1, end=end+bool(end_column)))
        files[f]["theorems"] += 1
        files[f]["bounded"] += int(row["bounded"])
        occurrences = {}
        keys = defaultdict(lambda: defaultdict(set))
        kernel_keys.append(keys)
        examples = {shape: (steps, prop) for shape, (steps, prop) in row["examples"]}
        for (shape, anchor), (size, (context, count)) in row["shapes"]:
            key = (files[f]["tree"], shape)
            sizes[key] = size
            base, detail = anchor
            keys[base][shape].add(detail)
            steps, proposition = examples[shape]
            rules[key] = steps
            site = occurrences.setdefault(key, [ident, [], 0, [], [], proposition])
            if context not in site[3]:
                site[3].append(context)
            site[2] += count
        for key, site in occurrences.items():
            fragments[key].append(site)
        for module, target, adapter, reference in row["uses"]:
            uses.append((ident, (row["batch"], module, target), adapter, reference))

    # Cross-reference text hits by declaration source range, including attributes/docstrings.
    starts = defaultdict(dict)
    for i, b in enumerate(bodies):
        starts[b.file][b.start] = i
    lexical = {}
    for i, d in enumerate(declarations):
        for start in range(d["start"], d["end"]+1):
            body_id = starts[d["file"]].get(start)
            if body_id is not None:
                name = bodies[body_id].name
                if d["name"] == name or d["name"].endswith("." + name):
                    lexical[i] = body_id
                    break
    groups = []
    for key, sites in fragments.items():
        if len(sites) < 2:
            continue
        # Compare the two detectors only where both identified a declaration body.
        groups.append(dict(term=key[1], size=sizes[key], rules=rules[key], sites=sites))
    groups.sort(key=lambda g: (-g["size"], -len(g["sites"]), g["term"]))
    for i, d in enumerate(declarations):
        d["lexical"] = lexical.get(i)
    locate(root, modules, files, declarations, groups, kernel_keys, jobs)
    return declarations, groups, [[s, by_name[t], adapter, ref] for s, t, adapter, ref in uses]


def generate(root, paths, output, text_only, jobs):
    sources = read_sources(root, paths)
    if not sources:
        raise ValueError("no Lean sources matched the selected paths")
    files = []
    bodies = []
    for p, raw in sources.items():
        text = raw.decode()
        file_bodies = list(tactic_bodies(len(files), text))
        files.append(dict(path=str(p), tree=p.parts[0], area=area(p), source=text.splitlines(),
                          bodyLines=sum(len(b.lines) for b in file_bodies),
                          sha256=hashlib.sha256(raw).hexdigest(), theorems=0, bounded=0,
                          status="Source only" if text_only else "Awaiting reader"))
        bodies.extend(file_bodies)
    cover, pairs, frequent = scan_pairs(bodies, files)
    for i, f in enumerate(files):
        f["matched"] = len(cover[i])
    witnesses = list(witness_sites(bodies))
    decls, groups, direct = ([], [], []) if text_only else semantic(root, files, bodies, jobs)
    if read_sources(root, paths) != sources:
        raise RuntimeError("Lean sources changed during scan. Rerun to capture one snapshot.")
    data = dict(files=files, bodies=[dict(file=b.file, name=b.name, start=b.start) for b in bodies],
                pairs=pairs, frequent=frequent, witnesses=witnesses, declarations=decls, groups=groups, direct=direct,
                root=str(root), head=subprocess.check_output(["git", "rev-parse", "--short", "HEAD"],
                cwd=root, text=True).strip(), date=datetime.now(timezone.utc).isoformat(timespec="minutes"),
                textOnly=text_only)
    write_page(data, output)
    located = sum(bool(site[1]) for group in groups for site in group["sites"])
    total_sites = sum(len(group["sites"]) for group in groups)
    print(f"{output}\n{len(files)} files, {len(decls)} inspected theorems, "
          f"{len(groups)} shared term shapes, {len(direct)} kernel-checked uses.")
    if total_sites:
        possible = sum(
            1 for g in groups for s in g["sites"] if s[4] and not s[1])
        print(f"{total_sites} theorem–fragment matches: {located} located, {possible} candidate-only, "
              f"{total_sites-located-possible} without a source span.")


def write_page(data, output):
    packed = gzip.compress(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode(), mtime=0)
    page = (HERE / "map.html").read_text().replace("SCAN_PAYLOAD", base64.b64encode(packed).decode())
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf8", dir=output.parent, delete=False) as tmp:
        tmp.write(page)
    os.replace(tmp.name, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path, help="optional file/directory filters from repo root")
    parser.add_argument("--output", "-o", type=Path, required=True, help="destination HTML file")
    parser.add_argument("--text-only", action="store_true", help="skip Lake and elaborated proof terms")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1),
                        help="concurrent Lean source replays (default up to 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    output = args.output.resolve()
    if output.suffix.lower() != ".html":
        parser.error("--output must name an HTML file")
    if output == (HERE / "map.html").resolve():
        parser.error("choose an output other than the map template")
    generate(root, args.paths, output, args.text_only, args.jobs)


if __name__ == "__main__":
    main()
