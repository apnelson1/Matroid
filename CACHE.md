# Matroid build cache

Matroid publishes prebuilt build artifacts for its own library, so you can start working on the repository without compiling the whole library locally. The public cache service (`matroid-cache`) is declared directly in `lakefile.toml` via `[[cache_service]]` and `downloadCacheService`, so no per-user Lake configuration is required.

## Everyday use

```bash
lake cache get --package=Matroid
lake build
```

`lake cache get --package=Matroid` downloads Matroid's prebuilt outputs from `matroid-cache` (declared in `lakefile.toml`), and `lake build` restores them into `.lake/build` while Lake fetches Mathlib's prebuilt barrel automatically.

You can also run bare `lake cache get` to query Reservoir for all dependencies as well, though when dependencies track unreleased commits on `master` it will probe up to `--max-revs` (default 100) revisions per dependency before moving on.

Options of `lake cache get` worth knowing (`lake cache get --help` lists all of them):

| Option | Effect |
| --- | --- |
| `--package=Matroid` | fetch only Matroid's cache (recommended; also required when passing `--rev`) |
| `--max-revs=<n>` | how many revisions back from `HEAD` to search (default 100) |
| `--rev=<commit>` | look up artifacts for exactly that commit (use with `--package=Matroid`) |
| `--mappings-only` | download the input-to-output index without the artifacts |
| `--force-download` | re-download files that are already in the local cache |
| `-v` | print the cache service URLs that are actually queried |

## What the cache contains

Lake tracks build products per module: each `.olean`, object file, and intermediate product is stored under a hash of the inputs that produced it. A commit's cache entry is therefore keyed by the commit, the Lean toolchain named in `lean-toolchain`, and the platform, and it exists only for commits that CI has built.

Artifacts fetched by `lake cache get` land in the local Lake cache (`~/.cache/lake` on Linux, or the directory named by `LAKE_CACHE_DIR`). Matroid's `lakefile.toml` sets `restoreAllArtifacts = true`, so Lake restores them into `.lake/build` (hard-linking when the local cache is on the same filesystem, or copying otherwise), where the language server and `lake env` find them.

Because artifacts are keyed by exact input hashes, they are reused only where your sources match the ones that were built. Editing a module means that module and its dependents are rebuilt; everything else is restored from the cache.

## Troubleshooting

### `error: multi-package 'cache get' requires a Reservoir service`

An older setup wrote `defaultService = "matroid-r2-public"` into `~/.lake/config.toml`, overriding Lake's built-in Reservoir default. Remove `defaultService` (and the obsolete `matroid-r2-public` service entry) from `~/.lake/config.toml` so Reservoir is the default again.

### `warning: Matroid: package has changes; only artifacts for committed code will be downloaded`

The working tree has uncommitted changes. Lake looks artifacts up by the committed revision, so commit or stash if you want the cache to line up with your sources.

### Nothing has been published for your commit

Artifacts are uploaded for commits on `main`. A local commit, a side branch, or a commit whose CI run failed has no published artifacts, and that code is compiled locally instead. `--package=Matroid --rev=<commit>` fetches a neighbouring published commit if one helps.

### The build became slow again after `lake update`

The `lean-toolchain` or the Mathlib revision changed, and artifacts for the new toolchain exist only after CI has built it.

### `lake cache services`

Lists the cache services configured for this workspace, one per line; `matroid-cache` and `reservoir` should appear among them.

Note that `lake cache clean` deletes the whole local Lake cache directory served by your toolchain, which other projects on the machine also use. It is rarely what you want when a single commit fails to restore.
