# Proof repetition map

From the repository root, run the scanner and open the resulting standalone HTML in a modern browser.

```sh
python3 scripts/proofs/proof_map.py --output ../proof-map.html
```

Select an area, a file and a fragment to compare the highlighted Lean source on both sides. Use either occurrence picker to visit additional spans in the same declaration. The file links open the selected line and column in VS Code. The coverage panel lists every file in the selection, including files with zero hits and files whose semantic analysis was skipped.

Pass repository-relative paths to narrow the corpus. Both sides of a match must be included. For a source-only scan, add `--text-only`.

```sh
python3 scripts/proofs/proof_map.py Matroid/GraphTheory Matroid/ForMathlib --output ../graph-proofs.html
python3 scripts/proofs/proof_map.py --text-only --output ../source-proofs.html
```

## Evidence in the map

- **Repeated authored steps**. Each pair of distinct written steps confirmed in the same source span in D declarations earns D − 1 points when D ≥ 3. Constructing or unpacking a named representation can earn the same points independently. Ties use the previous written-step score and then term size. All matched fragments are selectable, including zero scores. Nested fragments with identical credited evidence and score share a rank with their enclosing fragment. Tile area and labels show total duplicated source lines, counting each matched line once per file. Dot notation counts under its resolved Lean name. Possible spans and whole multi-line or semicolon-separated tactic blocks are excluded from scoring. Select a fragment to see the score breakdown and its source.
- **Shared proof terms** counts theorems containing the same normalized application tree as another theorem. The reader traverses kernel theorem values, strips outer lambdas and compares explicit arguments. The key preserves named constants, argument order, de Bruijn variable indices, lambdas, lets, projections and literals. It omits universe arguments, binder types and implicit arguments of known constants. A shared shape can occur at different types. The picker uses a confirmed written expression when available, or gives an example proposition and the named rules in the fragment. When available, each side shows the type Lean inferred for one kernel occurrence in that declaration. Other occurrences can instantiate the same shape differently. The full rule list counts repeated applications and the highlighted source identifies the expression or generating tactic. Expand **Normalized proof term** to inspect the common tree. The separate missed-by-source view restricts comparisons to pairs of tactic bodies that share no qualifying source window. Calls hidden behind helper theorems can conceal a shared argument.
- **Kernel-checked reuse** shows one named theorem used at the complete type of another, directly or by projecting one conjunct, including underneath an existential. A type hash shortlists candidates. Lean's kernel then checks the proposed term under the combined imports. Direct matches are checked in one orientation per pair. The map records whether either current proof directly calls the other declaration. A result establishes type compatibility under the combined imports. Existing dependencies, axioms and the import order of a possible refactor are separate questions.
- **Matched source lines** counts distinct positions in repeated four-line windows in tactic bodies. The scanner strips comments and whitespace and normalizes some local binders. The within-file measure requires two declarations in the same file.
- **Unpack → construct** shows a destructured name mentioned in a constructor or `use` within eight nonblank lines. Each hit includes the intervening source.

## Coverage and bounds

The scanner reads tracked and unignored untracked Lean files that exist in the working tree. Source and term-shape matches stay within each top-level tree. Semantic analysis uses the checkout's Lake executable, toolchain and local `.ilean` and `.olean` artifacts. It asks Lake to verify their build traces with `--no-build --no-cache`. A file with missing artifacts or an unconfirmed build stays in the source scan. To include a configured module with outdated artifacts, build that module with Lake and rerun. The scanner does not build missing modules.

The semantic reader takes each source-indexed theorem body from its defining module’s constants, including term-mode proofs. It skips theorem values that directly contain `sorryAx`. It does not inspect every dependent theorem for axioms. For files with shared shapes, the scanner compiles a temporary Lean linter with the checkout's `lean` and `leanc`. It re-elaborates each source with Lake's module setup when available. No replay writes build outputs. Set `--jobs N` to control concurrent replays.

An **Expression** span comes from the expression at the root of a term-info node in the declaration body. A **Tactic** span comes from a fragment of a newly assigned goal in that tactic's post-state. If several tactics build the fragment together, Lean may supply a range spanning the block. Within each theorem, the replay compares constants, explicit arguments and local references. Each local reference records the binder name and the number of nearer binders with that name. If different kernel shapes still share a key, the replay compares their full applications, including implicit arguments and binder domains. The comparison skips metadata and universe levels, and gives no secondary key for open metavariables or terms exceeding 1,024 nodes. Every eligible kernel shape in the theorem participates, including shapes seen in only one declaration. A dashed **Possible** span has unresolved attribution. **Located** requires a unique shape under these comparisons. Cross-theorem matching uses de Bruijn indices. The map keeps the smallest ranges within each evidence class and prefers expressions on equal ranges. Kernel occurrences and located source spans are counted separately. One tactic can generate several occurrences, and Lean can elaborate the shape at additional written sites while constructing the final proof. A fragment without a recorded range is marked **No source span**. The coverage panel includes replay failures.

The default term filter requires 4–36 visible nodes and at least two proof-headed applications. The head must be a theorem or a constructor of an inductive proposition. The reader visits up to 12,000 nodes and depth 150 per theorem. Files that hit a traversal bound are marked in coverage. The source detector uses a minimum of 100 characters per four-line window and omits pair details for windows occurring more than 40 times. Counts include those common windows. Kernel checks compare declarations in the same successfully imported batch. If modules cannot be imported together, the reader retries smaller batches.

## Regression check

```sh
python3 -m unittest scripts.proofs.test_proof_map -v
```

The Lean control compares `use` and `refine` proofs under renamed binders, changes the order of the conclusion as a negative control, checks reuse through an existential projection, verifies the written tactic spans and checks two separate expression spans in one proof. Additional controls cover shadowed binders, collisions resolved by implicit arguments, collisions that remain possible, and independent modules exporting different proofs under the same name.
