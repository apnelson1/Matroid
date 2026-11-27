# Import and module tools

## Matroid import list

Keeps `Matroid.lean` synchronized with the `.lean` modules under the `Matroid/` directory.

What it does:

- Scans `Matroid/` recursively for all `.lean` files and computes their module names `Matroid.<path.with.dots>`.
- Parses `Matroid.lean` for existing lines of the form `public import Matroid.xxx` and `-- public import Matroid.xxx`.
- Adds missing modules as enabled `public import Matroid.xxx` lines.
- Rewrites `Matroid.lean` as a sorted list by module name, preserving any pre-existing comment markers (i.e. lines starting with `-- public import`).

### Usage

From the repo root:

```bash
uv run --no-project python scripts/imports/update_matroid_imports.py --dry-run
uv run --no-project python scripts/imports/update_matroid_imports.py
uv run --no-project python scripts/imports/update_matroid_imports.py --comment
uv run --no-project python scripts/imports/update_matroid_imports.py --all --dry-run
```

Options:

- `--root <path>`: explicitly set the repo root (defaults to the repository root).
- `--matroid-dir <path>`: path to the `Matroid/` directory (defaults to `<root>/Matroid`).
- `--matroid-file <path>`: path to `Matroid.lean` (defaults to `<root>/Matroid.lean`).
- `--dry-run`: show what would change without modifying files.
- `--comment`: when adding missing modules, write them as commented imports (`-- public import ...`).
- `--all`: include all discovered modules (opt-out of ignore rules).

Notes:

- Existing commented imports such as `-- public import Matroid.GraphTheory.Graph.Bipartite` are kept commented.
- New entries are added as enabled `public import ...` lines by default; you can use `--comment` to add them commented out instead.
- By default, modules matching any regex in `.matroidignore` (in `scripts/imports`) are ignored; use `--all` to include them.

### Ignore rules (`.matroidignore`)

Place a `.matroidignore` file next to this script (`scripts/imports/.matroidignore`). Each non-empty, non-comment line is a Python regular expression tested against full module names like `Matroid.GraphTheory.Graph.Basic`.

Example patterns:

```
# Ignore experimental or WIP modules
^Matroid\.Experiments\.
^Matroid\.Exercises\.
^Matroid\.WIP\.

# Ignore any module with 'scratch' in the path
scratch
```

---

## Import minimization

Detects and marks inefficient Mathlib imports that could be replaced with more direct imports.

What it does:

- Scans all `.lean` files in the project (excluding `.lake` and hidden directories).
- For each Mathlib import, checks if the file still compiles when the import is replaced with its transitive imports.
- If compilation succeeds, the import is inefficient (more direct imports are available).
- Marks inefficient imports with a `-- inefficient import` comment.

### Usage

From the repo root:

```bash
uv run --no-project python scripts/imports/detect_inefficient_imports.py
```

Configuration:

- `MATHLIB_PATH`: Path to mathlib (defaults to `.lake/packages/mathlib`).
- `TARGET_DIR`: Directory to scan for `.lean` files (defaults to `.`).

Notes:

- The script modifies files in place, adding `-- inefficient import` comments to imports that can be improved.
- Already marked imports (containing `-- inefficient`) are skipped.
- The script compiles each test case using `lake env lean` to verify changes.
- Headers may contain `module`, `prelude`, nested comments, and `public`, `meta`,
  or `all` import modifiers. Replacement imports respect visibility through both
  import steps. The scanner supports complete single-line imports with ASCII
  module names; other layouts end the scan. Imports with trailing multiline
  block comments are left untouched.
- Compilation checks the current file, not compatibility with downstream users
  of its exported API. Interrupted compilation restores the source file.

Run the regression tests, including Lean checks of import visibility and `meta`
evaluation, from the repository root:

```bash
uv run --no-project python -m unittest scripts.imports.test_detect_inefficient_imports -v
```

---


## Compile-checked import minimization

Give the minimizer one or more Lean files from the Lake workspace root.

```sh
python3 scripts/imports/minimize_imports.py Matroid/ForMathlib/Bool.lean
```

The script compiles each starting header and uses the structured edit from `#min_imports` as its first candidate. If that candidate is unavailable or fails compilation, it tries `#norm_imports` and then visits the remaining imports in a queue. Each queue item tries deletion followed by replacement with the imported module's direct dependencies. A successful replacement adds those dependencies to the queue. The queue revisits survivors until a pass accepts no changes. The queue and import graph use the detector's single-line import syntax.

The script processes dependencies before their importers. It forwards lost visibility to direct importers when their other imports do not already provide it. Files selected on the command line get the full search. Other files run the queue on their forwarded imports. For a library root reached through propagation, the script keeps the forwarded imports so the root can continue to re-export them.

The change removes trailing `-- inefficient import` markers from selected files and files receiving forwarded imports. Other text on the import line is kept for the normal comment handling. A change that only removes markers requires the baseline compilation for the selected file and skips downstream rebuilds.

Trials use temporary sources. Each completed module is recorded in `scripts/imports/.minimize-imports-progress.json` before its accepted changes are saved to the Lean file. An interrupted or failed run keeps the checkpoint and any saved changes. Use `--resume` to resume with the checkpoint's surviving targets, or pass a new target list explicitly.

```sh
systemd-run --user --scope --quiet -p TasksMax=10 nice -n 15 \
  python3 scripts/imports/minimize_imports.py --jobs 2 --resume
```

When files have changed, the script lists the differences and asks `Resume using the current files? [y/N]`. Answering `y` uses the current files as the starting point for the affected modules and their importers, retains pending import forwards, and reuses unaffected results. Declining leaves the saved checkpoint intact. Resume from the same Lean and Lake environment.

If a file fails to compile with its original imports and dependencies, the script leaves it untouched and continues with independent files. The final report on stderr lists the Lean diagnostics and the downstream files skipped because of those failures. The checkpoint retains failures across interruptions. A run that reaches this report exits successfully and removes the checkpoint. A failure introduced by an import edit stops the run and keeps the checkpoint.

After reconciliation, the baseline check uses a separate build with the pending import forwards inherited from the checkpoint. This lets the check account for earlier saved edits while evaluating changes made since reconciliation separately.

On resume, `--accept-baseline-edit FILE` can confirm an intentional change in advance when the only change is to an unprocessed file that no other file in the checkpoint imports.

In this repository the consumer check covers the modules reachable from the Lake library roots and the explicitly selected files. Run with built dependencies for the current sources so unmodified dependencies can be loaded from the Lake cache. Each Lean command uses one worker and runs under `nice` where available.

To inspect a validated patch before changing Lean files, pass `--patch`.

```sh
python3 scripts/imports/minimize_imports.py --patch Matroid/ForMathlib/Bool.lean > imports.patch
git apply --check imports.patch
```

Use `--jobs 2` to process independent modules concurrently. A module starts after all its dependencies have finished and their forwarded imports have been merged. Trials within each module still run in order. The default is one job. If a Lean command runs out of task slots, the script retries that command by itself before resuming parallel work.

On Linux, use a single scope for a hard limit on the total number of threads and processes in the run.

```sh
systemd-run --user --scope --quiet -p TasksMax=10 nice -n 15 \
  python3 scripts/imports/minimize_imports.py --jobs 2 file1.lean file2.lean
```

```sh
python3 -m unittest scripts.imports.test_minimize_imports -v
```

---

## Lean module headers

`Modulize.lean` adds module headers and public sections to the supplied files:

```sh
lake env lean --run scripts/imports/Modulize.lean file1.lean file2.lean
```

Pass `--meta` before the file names for meta imports and sections. The command edits those files.
