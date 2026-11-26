module

public import Matroid.ForMathlib.Finset
public import Mathlib.Topology.Separation.Connected
public import Matroid.MiniTauCeti.JCT.Analysis.Convex.Segment
public import Matroid.MiniTauCeti.JCT.Topology.Path
public import Matroid.ForMathlib.Topology.MetricSpace

/-!
# Polygonal paths

A `PolygonalPath x y` is a finite sequence of points starting at `x` and ending at `y`, thought of
as the piecewise-linear path that visits them in order. It carries strictly more information than
the set it traces out (`toSet`) or the path that traverses it (`toPath`): the list of vertices is
part of the data.

The operations here apply to paths with arbitrary endpoints. The cyclic polygon API, including
rotation and closed simplicity, is in `Matroid.MiniTauCeti.JCT.Geometry.Polygon.Basic`; its
correspondence with closed paths is in `Matroid.MiniTauCeti.JCT.Geometry.Polygon.PolygonalPath`.

## Main definitions

* `PolygonalPath x y` : the type of polygonal paths from `x` to `y`. The base case `nil x` has no
  segments at all, and `direct x y` is the single segment from `x` to `y`.
* `vertices`, `edges`, `internal`, `length` : the combinatorial data.
* `ofList` : build a path with at least one segment from its list of internal vertices.
* `append`, `snoc`, `reverse`, `drop` : concatenation, reversal, and suffixes.
* `cast` : transport along equalities of the endpoints.
* `toSet` : the set of points covered, defined by recursion; `toSet_eq_range_toPath` identifies it
  with the range of the parametrization.
* `toPath` : the topological path traversing `P`, used only to interface with topology.
* `breakAt`, `subdivide` : cut at, resp. insert, a point of `toSet` as a vertex. Purely
  combinatorial, so they are stated before the parametrization and need no topology.
* `firstTip`, `lastTip` : the far end of the first segment and the near end of the last.
* `IsSimple` : distinct vertices, and distinct segments meeting only in shared endpoints.
* `IsTrivial`, `HasNondegenerateEdges` : all vertices equal, resp. no segment is a point.

## Main statements

The characterization to work from is `isSimple_append_iff`:
```
(A.append B).IsSimple ↔ A.IsSimple ∧ B.IsSimple ∧ A.toSet ∩ B.toSet ⊆ {y}
```
i.e. a concatenation is simple exactly when the two pieces meet only at the point they share.
`isSimple_cons_iff` is the case `A = direct x y`; the closed analogue is the bridge to
`Polygon.IsSimple`.

`injective_toPath_iff` connects `IsSimple` to the parametrization, and
`simpleArc` extracts a specified simple path with the same endpoints whose traced set is
contained in the original path. `Path.exists_polygonalPath_of_finite_cuts` assembles
polygonal representatives of finitely many subpaths into a representative of the whole path.

The base case `nil x` has no segments and is the identity for concatenation. `toSet` is defined
recursively over segments, while `toPath` supplies the topological parametrization; the theorem
`toSet_eq_range_toPath` connects the two views. Simplicity is defined combinatorially and related to
injectivity of `toPath` by `injective_toPath_iff`.
-/

@[expose] public section

open Set Function List unitInterval

variable {α : Type*} {a b c x y z : α} {L : List α}

/-- A polygonal path from `x` to `y` : a finite sequence of points beginning at `x` and ending at
`y`, to be joined consecutively by line segments. -/
inductive PolygonalPath : α → α → Type _ where
  /-- The path that stays at `x`, with no segments. -/
  | nil (x : α) : PolygonalPath x x
  /-- Prepend the segment from `a` to `b` to a path starting at `b`. -/
  | cons (a b : α) {c : α} (as : PolygonalPath b c) : PolygonalPath a c

namespace PolygonalPath

/-- The path consisting of the single segment from `x` to `y`. -/
def direct (x y : α) : PolygonalPath x y := cons x y (nil y)

/-- Transport a path along equalities of its endpoints. Needed whenever a `Polygon` operation moves
the base point, since the endpoints then agree only propositionally. -/
def cast (P : PolygonalPath x y) {x' y' : α} (hx : x = x') (hy : y = y') : PolygonalPath x' y' :=
  hx ▸ hy ▸ P

@[simp] lemma cast_rfl (P : PolygonalPath x y) : P.cast rfl rfl = P := rfl

/-! ### Vertices, edges, length -/

/-- All the vertices of `P`, in order; a nonempty list beginning with `x` and ending with `y`. -/
def vertices : ∀ {x y : α}, PolygonalPath x y → List α
  | _, _, nil x => [x]
  | _, _, cons a _ as => a :: as.vertices

@[simp] lemma vertices_nil (x : α) : (nil x).vertices = [x] := rfl

@[simp] lemma vertices_cons (a b : α) (P : PolygonalPath b c) :
    (cons a b P).vertices = a :: P.vertices := rfl

@[simp] lemma vertices_direct (x y : α) : (direct x y).vertices = [x, y] := rfl

/-- The edges of `P`, as the list of ordered pairs of consecutive vertices. (Compare
`SimpleGraph.Walk.darts`, which is the same construction for walks in a graph; `Polygon.edgeSet`
is the corresponding *set* of points.) -/
def edges : ∀ {x y : α}, PolygonalPath x y → List (α × α)
  | _, _, nil _ => []
  | _, _, cons a b as => (a, b) :: as.edges

@[simp] lemma edges_nil (x : α) : (nil x).edges = [] := rfl

@[simp] lemma edges_cons (a b : α) (P : PolygonalPath b c) :
    (cons a b P).edges = (a, b) :: P.edges := rfl

@[simp] lemma edges_direct (x y : α) : (direct x y).edges = [(x, y)] := rfl
/-- The number of segments of `P`. -/
def length : ∀ {x y : α}, PolygonalPath x y → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ _ as => as.length + 1

@[simp] lemma length_nil (x : α) : (nil x).length = 0 := rfl

@[simp] lemma length_cons (a b : α) (P : PolygonalPath b c) :
    (cons a b P).length = P.length + 1 := rfl

@[simp] lemma length_direct (x y : α) : (direct x y).length = 1 := rfl

/-- The vertices of `P` other than its two endpoints. Junk (namely `[]`) when `P = nil x`. -/
def internal (P : PolygonalPath x y) : List α := P.vertices.tail.dropLast

variable (P : PolygonalPath x y)

@[simp] lemma internal_nil (x : α) : (nil x).internal = [] := rfl

@[simp] lemma internal_direct (x y : α) : (direct x y).internal = [] := rfl

/-- Note the nondegeneracy hypothesis: `(cons a b (nil b)).internal` is `[]`, not `[b]`. -/
lemma internal_cons {P : PolygonalPath b c} (h : 0 < P.length) :
    (cons a b P).internal = b :: P.internal := by
  cases P with
  | nil => simp at h
  | cons _ _ P =>
    simp only [internal, vertices_cons, List.tail_cons]
    rw [List.dropLast_cons_of_ne_nil (by cases P <;> simp)]

@[simp] lemma cast_vertices {x' y' : α} (hx : x = x') (hy : y = y') :
    (P.cast hx hy).vertices = P.vertices := by
  subst x' y'
  rfl

@[simp] lemma cast_length {x' y' : α} (hx : x = x') (hy : y = y') :
    (P.cast hx hy).length = P.length := by
  subst x' y'
  rfl

@[simp] lemma vertices_length : P.vertices.length = P.length + 1 := by
  induction P with
  | nil => rfl
  | cons _ _ P ih => simp [ih, Nat.add_comm]

@[simp] lemma edges_length : P.edges.length = P.length := by
  induction P <;> simp_all

@[simp] lemma internal_length : P.internal.length = P.length - 1 := by
  simp [internal, List.length_dropLast]

@[simp] lemma vertices_ne_nil : P.vertices ≠ [] := by
  intro h
  simpa using (congrArg List.length h)

@[simp] lemma vertices_head? : P.vertices.head? = some x := by
  cases P <;> rfl

@[simp] lemma vertices_getLast? : P.vertices.getLast? = some y := by
  induction P with
  | nil => rfl
  | cons _ _ P ih => simp [List.getLast?_cons, ih]

lemma first_mem_vertices : x ∈ P.vertices := by
  cases P <;> simp

lemma last_mem_vertices : y ∈ P.vertices := by
  induction P with
  | nil => simp
  | cons _ _ P ih => simp [ih]

lemma vertices_eq_cons : P.vertices = x :: P.vertices.tail :=
  (List.cons_head?_tail P.vertices_head?).symm

lemma vertices_eq_concat : P.vertices = P.vertices.dropLast ++ [y] :=
  (List.dropLast_append_getLast? y P.vertices_getLast?).symm

/-- Reassembling the vertex list. -/
@[grind =]
lemma cons_internal_concat (h : 0 < P.length) : x :: (P.internal ++ [y]) = P.vertices := by
  have ht : P.vertices.tail ≠ [] := by
    cases P with | nil => simp at h | cons => simp
  rw [internal, ← List.cons_append, ← List.dropLast_cons_of_ne_nil ht,
    ← P.vertices_eq_cons, ← P.vertices_eq_concat]

@[simp, grind =]
lemma cons_internal (h : 0 < P.length) : x :: P.internal = P.vertices.dropLast := by
  have ht : P.vertices.tail ≠ [] := by
    cases P with | nil => simp at h | cons => simp
  rw [internal, ← List.dropLast_cons_of_ne_nil ht, ← P.vertices_eq_cons]

@[simp, grind =]
lemma internal_concat (h : 0 < P.length) : P.internal ++ [y] = P.vertices.tail := by
  have hEq := P.cons_internal_concat h
  rw [P.vertices_eq_cons] at hEq
  exact (List.cons.inj hEq).2

lemma edges_eq_zip : P.edges = P.vertices.zip P.vertices.tail := by
  induction P with | nil => simp | cons a b P ih => _
  rw [vertices_cons, edges_cons, List.tail_cons, ih, P.vertices_eq_cons]
  simp only [List.tail_cons, List.zip_cons_cons]

lemma mem_edges_iff {s : α × α} : s ∈ P.edges ↔ ∃ i, ∃ h : i + 1 < P.vertices.length,
    s = (P.vertices[i], P.vertices[i + 1]) := by
  rw [P.edges_eq_zip, List.mem_iff_getElem]
  have hzip : (P.vertices.zip P.vertices.tail).length = P.length := by
    rw [← P.edges_eq_zip, P.edges_length]
  exact ⟨by grind, fun ⟨i, hi, h⟩ ↦ ⟨i, by grind⟩⟩

lemma fst_mem_vertices {s : α × α} (hs : s ∈ P.edges) : s.1 ∈ P.vertices := by
  rw [P.edges_eq_zip] at hs
  exact List.of_mem_zip hs |>.1

lemma snd_mem_vertices {s : α × α} (hs : s ∈ P.edges) : s.2 ∈ P.vertices := by
  rw [P.edges_eq_zip] at hs
  exact List.mem_of_mem_tail (List.of_mem_zip hs |>.2)

/-- A path with no segments is `nil`. Stated for a closed path, which is the only case in which the
hypothesis can hold. -/
lemma eq_nil_of_length_eq_zero (P : PolygonalPath x x) (h : P.length = 0) : P = nil x := by
  cases P with
  | nil => rfl
  | cons => simp at h

lemma length_pos_of_ne (h : x ≠ y) : 0 < P.length := by
  cases P with
  | nil => exact (h rfl).elim
  | cons => simp

lemma length_pos_iff : 0 < P.length ↔ P.vertices.tail ≠ [] := by
  cases P <;> simp

/-! ### Paths from lists -/

/-- The polygonal path from `x` to `y` whose internal vertices are the entries of `L`. Never `nil`:
`ofList x [] y` is `direct x y`. -/
def ofList (x : α) (L : List α) (y : α) : PolygonalPath x y := match L with
  | [] => direct x y
  | a :: as => cons x a (ofList a as y)

@[simp] lemma ofList_vertices (x : α) (L : List α) (y : α) :
    (ofList x L y).vertices = x :: L ++ [y] := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => simp [ofList, ih]

@[simp] lemma ofList_internal (x : α) (L : List α) (y : α) : (ofList x L y).internal = L := by
  simp [internal, ofList_vertices]

@[simp] lemma ofList_length (x : α) (L : List α) (y : α) :
    (ofList x L y).length = L.length + 1 := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => simp [ofList, ih, Nat.add_comm]

/-- The `eta` rule for polygonal paths with at least one segment. -/
lemma ofList_internal_self (h : 0 < P.length) : ofList x P.internal y = P := by
  induction P with
  | nil => simp at h
  | @cons a b c P ih =>
    obtain hP | hP := em (0 < P.length)
    · grind [internal_cons hP, ofList]
    cases P with
    | nil => rfl
    | cons => simp at hP

/-- Paths with at least one segment are equivalent to lists of internal vertices. -/
def equivList (x y : α) : {P : PolygonalPath x y // 0 < P.length} ≃ List α where
  toFun P := P.1.internal
  invFun L := ⟨ofList x L y, by simp⟩
  left_inv P := Subtype.ext (ofList_internal_self P.1 P.2)
  right_inv L := ofList_internal x L y

/-- Induction on the list of internal vertices, for paths with at least one segment. -/
lemma list_induction {motive : PolygonalPath x y → Prop} (P : PolygonalPath x y)
    (h : ∀ L, motive (ofList x L y)) (hP : 0 < P.length) : motive P := by
  exact (P.ofList_internal_self hP) ▸ h _

/-- Strong induction on the number of segments. -/
lemma length_induction {motive : ∀ {x y : α}, PolygonalPath x y → Prop}
    (ih : ∀ {x y : α} (P : PolygonalPath x y),
      (∀ {u v : α} (Q : PolygonalPath u v), Q.length < P.length → motive Q) → motive P)
    (P : PolygonalPath x y) : motive P := by
  generalize hn : P.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n hrec => exact ih P fun Q hQ ↦ hrec Q.length (hn ▸ hQ) Q rfl

/-! ### Concatenation, reversal, suffixes -/

/-- Concatenate two polygonal paths, identifying the end of the first with the start of the
second. `nil` is a two-sided identity. -/
def append : ∀ {x y z : α}, PolygonalPath x y → PolygonalPath y z → PolygonalPath x z
  | _, _, _, nil _, q => q
  | _, _, _, cons a b as, q => cons a b (as.append q)

@[simp] lemma nil_append (Q : PolygonalPath x z) : (nil x).append Q = Q := rfl

@[simp] lemma cons_append (a b : α) (P : PolygonalPath b y) (Q : PolygonalPath y z) :
    (cons a b P).append Q = cons a b (P.append Q) := rfl

@[simp] lemma direct_append (x y : α) (Q : PolygonalPath y z) :
    (direct x y).append Q = cons x y Q := rfl

/-- Append a single segment at the end of `P`. -/
def snoc (P : PolygonalPath x y) (z : α) : PolygonalPath x z := P.append (direct y z)

/-- Traverse `P` backwards. -/
def reverse : ∀ {x y : α}, PolygonalPath x y → PolygonalPath y x
  | _, _, nil x => nil x
  | _, _, cons a b as => as.reverse.append (direct b a)

/-- The subpath of `P` from its `i`-th vertex to `y`, with the `i`-th vertex named `u`. The lemmas
about it assume `u` is indeed the `i`-th vertex and that `i < P.length`; outside that range it is
junk. -/
def drop (P : PolygonalPath x y) (u : α) (i : ℕ) : PolygonalPath u y :=
  ofList u ((P.vertices.drop (i + 1)).dropLast) y

variable (Q : PolygonalPath y z)

@[simp] lemma append_nil : P.append (nil y) = P := by
  induction P <;> simp_all

@[simp] lemma append_vertices : (P.append Q).vertices = P.vertices ++ Q.vertices.tail := by
  induction P with
  | nil => simpa using Q.vertices_eq_cons
  | cons _ _ P ih => simp [ih]

@[simp] lemma append_edges : (P.append Q).edges = P.edges ++ Q.edges := by
  induction P <;> simp_all

@[simp] lemma append_length : (P.append Q).length = P.length + Q.length := by
  induction P <;> simp_all [Nat.add_assoc, Nat.add_comm]

lemma append_assoc {w : α} (R : PolygonalPath z w) :
    (P.append Q).append R = P.append (Q.append R) := by
  induction P <;> simp_all

@[simp] lemma snoc_vertices : (P.snoc z).vertices = P.vertices ++ [z] := by
  simp [snoc]

@[simp] lemma snoc_length : (P.snoc z).length = P.length + 1 := by
  simp [snoc]

@[simp] lemma reverse_nil (x : α) : (nil x).reverse = nil x := rfl

@[simp] lemma reverse_vertices : P.reverse.vertices = P.vertices.reverse := by
  induction P with
  | nil => rfl
  | cons a b P ih =>
    simp only [reverse, append_vertices, ih, vertices_direct, List.tail_cons,
      vertices_cons, List.reverse_cons]

@[simp] lemma reverse_edges : P.reverse.edges = (P.edges.map Prod.swap).reverse := by
  induction P with
  | nil => rfl
  | cons a b P ih => simp [reverse, ih]

/-- The membership form of `reverse_edges`. -/
@[grind =]
lemma mem_reverse_edges {P : PolygonalPath x y} {s : α × α} :
    s ∈ P.reverse.edges ↔ s.swap ∈ P.edges := by
  simp only [reverse_edges, List.mem_reverse, List.mem_map, Prod.exists]
  exact ⟨fun ⟨u, v, huv, h⟩ ↦ h ▸ huv, fun h ↦ ⟨s.2, s.1, h, rfl⟩⟩

@[simp] lemma reverse_length : P.reverse.length = P.length := by
  induction P <;> simp_all [reverse]

@[simp] lemma reverse_append : (P.append Q).reverse = Q.reverse.append P.reverse := by
  induction P with
  | nil => simp
  | cons a b P ih => simp [reverse, ih, append_assoc]

@[simp] lemma reverse_reverse : P.reverse.reverse = P := by
  induction P with
  | nil => rfl
  | cons a b P ih => simp [reverse, ih, direct]

@[simp] lemma reverse_snoc : (P.snoc z).reverse = cons z y P.reverse := by
  simp [snoc, reverse, direct]

/-- Induction peeling off the *last* segment. -/
lemma snoc_induction {motive : ∀ {x y : α}, PolygonalPath x y → Prop} (nil : ∀ x, motive (nil x))
    (snoc : ∀ {x y : α} (P : PolygonalPath x y) (z : α), motive P → motive (P.snoc z))
    (P : PolygonalPath x y) : motive P := by
  have aux : ∀ {x y : α} (Q : PolygonalPath x y), motive Q.reverse := by
    intro x y Q
    induction Q with
    | nil x => simpa using nil x
    | cons a b Q ih =>
      rw [reverse]
      exact snoc Q.reverse a ih
  simpa using aux P.reverse

/-- Splitting at a vertex, exactly: no new vertices are created and nothing is dropped. Unlike with
a one-segment base case, this needs no hypothesis beyond `a` being a vertex — at an endpoint one of
the two pieces is `nil`. -/
lemma exists_append_eq_of_mem_vertices (ha : a ∈ P.vertices) :
    ∃ (A : PolygonalPath x a) (B : PolygonalPath a y), P = A.append B := by
  induction P generalizing a with
  | nil x =>
    simp only [vertices_nil, List.mem_singleton] at ha
    cases ha
    exact ⟨nil x, nil x, rfl⟩
  | @cons x b y P ih =>
    simp only [vertices_cons, List.mem_cons] at ha
    obtain rfl | ha := ha
    · exact ⟨nil a, cons a b P, rfl⟩
    obtain ⟨A, B, rfl⟩ := ih ha
    exact ⟨cons x b A, B, rfl⟩

@[simp, grind =]
lemma drop_zero (h : 0 < P.length) : P.drop x 0 = P := by
  simpa [drop, internal] using P.ofList_internal_self h

@[simp, grind =]
lemma drop_length (i : ℕ) (u : α) (hi : i < P.length) : (P.drop u i).length = P.length - i := by
  simp [drop, List.length_dropLast]
  omega

lemma drop_vertices (u : α) (i : ℕ) (hu : P.vertices[i]? = some u) (hi : i < P.length) :
    (P.drop u i).vertices = P.vertices.drop i := by
  induction P generalizing i u with
  | nil => simp at hi
  | @cons a b y P ih =>
    cases i with
    | zero =>
      simp only [vertices_cons, List.getElem?_cons_zero, Option.some.injEq] at hu
      subst u
      simpa using congrArg vertices (drop_zero (cons a b P) (by simp))
    | succ i =>
      simpa [drop, Nat.add_assoc] using ih u i (by simpa using hu) (by simpa using hi)

/-! ### Degenerate and nondegenerate paths -/

/-- A path all of whose vertices are equal; equivalently, a path whose image is a single point. -/
def IsTrivial (P : PolygonalPath x y) : Prop := ∀ z ∈ P.vertices, z = x

@[simp] lemma isTrivial_nil (x : α) : (nil x).IsTrivial := by simp [IsTrivial]

lemma IsTrivial.first_eq_last (h : P.IsTrivial) : x = y := (h y P.last_mem_vertices).symm

lemma IsTrivial.of_cons {P : PolygonalPath x y} (h : (cons a x P).IsTrivial) : P.IsTrivial := by
  intro z hz
  obtain rfl := h z (by simp [hz])
  refine h x ?_ |>.symm
  rw [vertices_cons]
  exact List.mem_cons_of_mem z P.first_mem_vertices

lemma isTrivial_iff_vertices_eq_replicate :
    P.IsTrivial ↔ P.vertices = List.replicate (P.length + 1) x := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · exact List.eq_replicate_iff.mpr ⟨by simp, fun z hz => h z hz⟩
  simpa [h] using hz

/-- No segment of `P` is degenerate, i.e. consecutive vertices are distinct. This is what a
"normalised" walk is; compare `Polygon.HasNondegenerateEdges`. -/
def HasNondegenerateEdges (P : PolygonalPath x y) : Prop := ∀ s ∈ P.edges, s.1 ≠ s.2

@[simp] lemma hasNondegenerateEdges_nil (x : α) : (nil x).HasNondegenerateEdges := by
  simp [HasNondegenerateEdges]

@[simp] lemma hasNondegenerateEdges_direct : (direct x y).HasNondegenerateEdges ↔ x ≠ y := by
  simp [HasNondegenerateEdges]

@[simp] lemma hasNondegenerateEdges_cons {P : PolygonalPath b y} :
    (cons a b P).HasNondegenerateEdges ↔ a ≠ b ∧ P.HasNondegenerateEdges := by
  simp [HasNondegenerateEdges]

@[simp] lemma hasNondegenerateEdges_append : (P.append Q).HasNondegenerateEdges ↔
      P.HasNondegenerateEdges ∧ Q.HasNondegenerateEdges := by
  simp only [HasNondegenerateEdges, append_edges, List.forall_mem_append]

@[simp] lemma hasNondegenerateEdges_reverse :
    P.reverse.HasNondegenerateEdges ↔ P.HasNondegenerateEdges := by
  simp only [HasNondegenerateEdges, mem_reverse_edges]
  exact ⟨fun h s hs ↦ (h s.swap (by simpa using hs)).symm, fun h s hs ↦ (h s.swap hs).symm⟩

/-- Remove consecutive equal vertices by recursion, preserving both endpoints. -/
def eraseDegenerate [DecidableEq α] : ∀ {x y : α}, PolygonalPath x y → PolygonalPath x y
  | _, _, nil x => nil x
  | _, _, cons a b P => if h : a = b then (P.eraseDegenerate).cast h.symm rfl
      else cons a b P.eraseDegenerate

@[simp] lemma eraseDegenerate_nil [DecidableEq α] (x : α) :
    (nil x).eraseDegenerate = nil x := rfl

@[simp] lemma eraseDegenerate_cons_self [DecidableEq α] (P : PolygonalPath x y) :
    (cons x x P).eraseDegenerate = P.eraseDegenerate := by simp [eraseDegenerate]

lemma eraseDegenerate_cons_of_ne [DecidableEq α] (hab : a ≠ b) (P : PolygonalPath b y) :
    (cons a b P).eraseDegenerate = cons a b P.eraseDegenerate := by
  simp [eraseDegenerate, hab]

lemma hasNondegenerateEdges_eraseDegenerate [DecidableEq α] (P : PolygonalPath x y) :
    P.eraseDegenerate.HasNondegenerateEdges := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    by_cases hab : a = b
    · subst b; simpa using ih
    · simpa [eraseDegenerate_cons_of_ne hab] using And.intro hab ih

lemma length_eraseDegenerate_le [DecidableEq α] (P : PolygonalPath x y) :
    P.eraseDegenerate.length ≤ P.length := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    by_cases hab : a = b
    · subst b; simpa using ih.trans (Nat.le_succ P.length)
    · simpa [eraseDegenerate_cons_of_ne hab] using Nat.succ_le_succ ih

lemma HasNondegenerateEdges.eraseDegenerate_eq [DecidableEq α]
    {P : PolygonalPath x y} (hP : P.HasNondegenerateEdges) : P.eraseDegenerate = P := by
  induction P with
  | nil => rfl
  | cons a b P ih =>
    obtain ⟨hab, hP⟩ := hasNondegenerateEdges_cons.mp hP
    rw [eraseDegenerate_cons_of_ne hab, ih hP]

lemma eraseDegenerate_eq_self_iff [DecidableEq α] (P : PolygonalPath x y) :
    P.eraseDegenerate = P ↔ P.HasNondegenerateEdges :=
  ⟨fun h ↦ h ▸ P.hasNondegenerateEdges_eraseDegenerate,
    HasNondegenerateEdges.eraseDegenerate_eq⟩

@[simp] lemma eraseDegenerate_idempotent [DecidableEq α] (P : PolygonalPath x y) :
    P.eraseDegenerate.eraseDegenerate = P.eraseDegenerate :=
  P.hasNondegenerateEdges_eraseDegenerate.eraseDegenerate_eq

/-! ### The set of points covered -/

section Segments

variable [AddCommGroup α] [Module ℝ α] {P : PolygonalPath x y}

/-- The set of points covered by `P`. For `nil x` this is `{x}`, not `∅`. -/
def toSet : ∀ {x y : α}, PolygonalPath x y → Set α
  | _, _, nil x => {x}
  | _, _, cons a b as => segment ℝ a b ∪ as.toSet

@[simp] lemma toSet_nil (x : α) : (nil x).toSet = ({x} : Set α) := rfl

@[simp] lemma toSet_cons (a b : α) (P : PolygonalPath b c) :
    (cons a b P).toSet = segment ℝ a b ∪ P.toSet := rfl

@[simp] lemma toSet_direct (x y : α) : (direct x y).toSet = segment ℝ x y := by
  simp [direct, right_mem_segment]

variable (P : PolygonalPath x y) (Q : PolygonalPath y z)

@[simp] lemma toSet_append : (P.append Q).toSet = P.toSet ∪ Q.toSet := by
  induction P with
  | nil => cases Q <;> simp [left_mem_segment]
  | cons a b P ih => simp [ih, union_assoc]

@[simp] lemma toSet_snoc : (P.snoc z).toSet = P.toSet ∪ segment ℝ y z := by
  simp [snoc]

@[simp] lemma toSet_reverse : P.reverse.toSet = P.toSet := by
  induction P with
  | nil => rfl
  | cons a b P ih => simp [reverse, ih, segment_symm, union_comm]

@[simp] lemma toSet_cast {x' y' : α} (hx : x = x') (hy : y = y') :
    (P.cast hx hy).toSet = P.toSet := by
  subst x' y'
  rfl

lemma toSet_eq_insert_biUnion : P.toSet = insert y (⋃ s ∈ P.edges, segment ℝ s.1 s.2) := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    rw [toSet_cons, ih]
    ext u
    simp only [edges_cons, List.mem_cons, mem_union, mem_insert_iff, mem_iUnion]
    grind

lemma toSet_eq_biUnion (h : 0 < P.length) : P.toSet = ⋃ s ∈ P.edges, segment ℝ s.1 s.2 := by
  induction P with
  | nil => simp at h
  | @cons a b y P ih =>
    obtain hP | hP := em (0 < P.length)
    · simp [toSet_cons, ih hP]
    cases P with
    | nil => simp [right_mem_segment]
    | cons => simp at hP

lemma mem_toSet_iff (h : 0 < P.length) {u : α} :
    u ∈ P.toSet ↔ ∃ s ∈ P.edges, u ∈ segment ℝ s.1 s.2 := by
  simp [P.toSet_eq_biUnion h]

lemma mem_toSet_of_mem_vertices {u : α} (hu : u ∈ P.vertices) : u ∈ P.toSet := by
  induction P with
  | nil => simpa using hu
  | cons a b P ih =>
    simp only [vertices_cons, List.mem_cons] at hu
    obtain rfl | hu := hu
    · exact mem_union_left _ (left_mem_segment ℝ _ b)
    exact mem_union_right _ (ih hu)

/-- The trichotomy every recursion over `toSet` splits along: a point of `cons u v P` is the
initial vertex, an interior point of the initial segment, or a point of the tail.

The forward direction separates membership in the first segment from membership in the tail. -/
@[grind =]
lemma mem_toSet_cons_iff {u v w : α} {P : PolygonalPath v w} {a : α} :
    a ∈ (cons u v P).toSet ↔ a = u ∨ a ∈ openSegment ℝ u v ∨ a ∈ P.toSet := by
  rw [toSet_cons, mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hseg | hP)
    · obtain rfl | hau := eq_or_ne a u
      · exact Or.inl rfl
      by_cases hav : a = v
      · subst hav
        exact Or.inr (Or.inr (P.mem_toSet_of_mem_vertices P.first_mem_vertices))
      exact Or.inr (Or.inl (mem_openSegment_of_ne_left_right
        (fun h ↦ hau h.symm) (fun h ↦ hav h.symm) hseg))
    exact Or.inr (Or.inr hP)
  rintro (rfl | hopen | hP)
  · exact Or.inl (left_mem_segment ℝ ..)
  · exact Or.inl (openSegment_subset_segment ℝ u v hopen)
  exact Or.inr hP

lemma vertices_subset_toSet : {u | u ∈ P.vertices} ⊆ P.toSet := fun _ => P.mem_toSet_of_mem_vertices

lemma segment_subset_toSet {s : α × α} (hs : s ∈ P.edges) : segment ℝ s.1 s.2 ⊆ P.toSet := by
  have hP : 0 < P.length := P.edges_length ▸ List.length_pos_of_ne_nil (ne_nil_of_mem hs)
  exact (P.toSet_eq_biUnion hP).symm ▸ subset_iUnion_of_subset s (subset_iUnion_of_subset hs le_rfl)

lemma toSet_nonempty : P.toSet.Nonempty := ⟨x, P.mem_toSet_of_mem_vertices P.first_mem_vertices⟩

lemma toSet_mono_drop (u : α) (i : ℕ) (hu : P.vertices[i]? = some u) (hi : i < P.length) :
    (P.drop u i).toSet ⊆ P.toSet := by
  induction P generalizing i u with
  | nil => simp at hi
  | @cons a b y P ih =>
    cases i with
    | zero =>
      simp only [vertices_cons, List.getElem?_cons_zero, Option.some.injEq] at hu
      subst u
      rw [drop_zero (cons a b P) (by simp)]
    | succ i =>
      have hi' : i < P.length := by simpa using hi
      simpa [drop, Nat.add_assoc] using (ih u i (by simpa using hu) hi').trans (subset_union_right)

/-! ### Simple paths -/

/-- `P.IsSimple` says that `P` has distinct vertices and that two distinct segments of `P` meet only
in endpoints common to both. Exactly parallel to `Polygon.IsSimple`; `nil x` is simple, and
`direct x x` is not. See `injective_toPath_iff` for the relation to the parametrization. -/
def IsSimple (P : PolygonalPath x y) : Prop := P.vertices.Nodup ∧ P.edges.Pairwise fun s t =>
    segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆ ({s.1, s.2} ∩ {t.1, t.2} : Set α)

@[simp] lemma isSimple_nil (x : α) : (nil x).IsSimple := by simp [IsSimple]

@[simp] lemma isSimple_direct : (direct x y).IsSimple ↔ x ≠ y := by
  simp [IsSimple, direct]

private lemma IsSimple.first_mem_segment {P : PolygonalPath x y} (h : P.IsSimple) {s : α × α}
    (hs : s ∈ P.edges) (hx : x ∈ segment ℝ s.1 s.2) : x = s.1 ∨ x = s.2 := by
  cases P with
  | nil => simp at hs
  | cons x b P =>
    simp only [edges_cons, List.mem_cons] at hs
    obtain rfl | hs := hs
    · simp
    simpa only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, true_or, true_and] using
      (((List.pairwise_cons.mp h.2).1 (s.1, s.2) hs) ⟨left_mem_segment ℝ x b, hx⟩)

/-- The basic recursion for simplicity: prepending a segment keeps a path simple exactly when the
new segment meets the old path only at the vertex they share. -/
lemma isSimple_cons_iff {P : PolygonalPath b y} :
    (cons a b P).IsSimple ↔ a ≠ b ∧ P.IsSimple ∧ segment ℝ a b ∩ P.toSet ⊆ {b} := by
  cases P with
  | nil => simp [IsSimple, right_mem_segment]
  | @cons b c y P =>
    let Q : PolygonalPath b y := cons b c P
    change (cons a b Q).IsSimple ↔ _
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hv := List.nodup_cons.mp h.1
      have he := List.pairwise_cons.mp h.2
      refine ⟨fun hab => hv.1 (hab ▸ Q.first_mem_vertices), ⟨hv.2, he.2⟩, fun u ⟨huS, huQ⟩ ↦ ?_⟩
      obtain ⟨s, hs, hus⟩ := Q.mem_toSet_iff (by simp [Q]) |>.mp huQ
      have huends := he.1 s hs ⟨huS, hus⟩
      obtain (rfl | rfl) := huends.1
      · apply (hv.1 ?_).elim
        obtain h | h := huends.2
        · exact h.symm ▸ Q.fst_mem_vertices hs
        exact h.symm ▸ Q.snd_mem_vertices hs
      rfl
    refine fun ⟨hab, hQ, hSQ⟩ ↦ ⟨?_, ?_⟩
    · change (a :: Q.vertices).Nodup
      rw [List.nodup_cons]
      exact ⟨fun haQ ↦ (hab (hSQ ⟨left_mem_segment ℝ a b, Q.mem_toSet_of_mem_vertices haQ⟩)), hQ.1⟩
    change List.Pairwise _ ((a, b) :: Q.edges)
    rw [List.pairwise_cons]
    refine ⟨fun s hs u hu ↦ ?_, hQ.2⟩
    obtain rfl : u = b := hSQ ⟨hu.1, Q.segment_subset_toSet hs hu.2⟩
    simp [hQ.first_mem_segment hs hu.2]

/-- The characterization to work from: a concatenation is simple exactly when both pieces are
simple and they meet only at the point they share. The closed analogue allows the two pieces to
meet at *both* shared endpoints; see `PolygonalPath.isSimpleLoop_append_iff`. -/
lemma isSimple_append_iff {A : PolygonalPath x y} {B : PolygonalPath y z} :
    (A.append B).IsSimple ↔ A.IsSimple ∧ B.IsSimple ∧ A.toSet ∩ B.toSet ⊆ {y} := by
  induction A with
  | nil x =>
    refine ⟨fun h ↦ ?_, ?_⟩
    · exact ⟨isSimple_nil x, h, fun u hu => by simpa using hu.1⟩
    exact fun h => h.2.1
  | @cons a b y A ih =>
    refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hAB⟩ ↦ ?_⟩
    · obtain ⟨hab, hAB, hSAB⟩ := isSimple_cons_iff.mp h
      obtain ⟨hA, hB, hAB'⟩ := ih.mp hAB
      refine ⟨isSimple_cons_iff.mpr ⟨hab, hA, fun u hu ↦ ?_⟩, hB, fun u hu ↦ ?_⟩
      · exact hSAB ⟨hu.1, by simpa using mem_union_left B.toSet hu.2⟩
      obtain huS | huA := hu.1
      · have hub : u = b := hSAB ⟨huS, by simpa using mem_union_right A.toSet hu.2⟩
        exact hub.trans (hAB' ⟨A.mem_toSet_of_mem_vertices A.first_mem_vertices, hub ▸ hu.2⟩)
      exact hAB' ⟨huA, hu.2⟩
    obtain ⟨hab, hA', hSA⟩ := isSimple_cons_iff.mp hA
    apply isSimple_cons_iff.mpr
    refine ⟨hab, ih.mpr ⟨hA', hB, fun u hu => hAB ⟨mem_union_right _ hu.1, hu.2⟩⟩, fun u hu ↦ ?_⟩
    rw [toSet_append] at hu
    obtain huA | huB := hu.2
    · exact hSA ⟨hu.1, huA⟩
    exact ((show u = y from hAB ⟨mem_union_left A.toSet
      hu.1, huB⟩).trans) (hSA ⟨(hAB ⟨mem_union_left A.toSet
      hu.1, huB⟩) ▸ hu.1, A.mem_toSet_of_mem_vertices A.last_mem_vertices⟩)

lemma isSimple_append_iff' {A : PolygonalPath x y} {B : PolygonalPath y z} :
    (A.append B).IsSimple ↔ A.IsSimple ∧ B.IsSimple ∧ A.toSet ∩ B.toSet = {y} := by
  rw [isSimple_append_iff]
  refine ⟨fun ⟨hA, hB, hsub⟩ ↦ ?_, ?_⟩
  · refine ⟨hA, hB, hsub.antisymm fun u hu ↦ ?_⟩
    obtain rfl : u = y := by simpa using hu
    exact ⟨A.mem_toSet_of_mem_vertices A.last_mem_vertices,
      B.mem_toSet_of_mem_vertices B.first_mem_vertices⟩
  exact fun ⟨hA, hB, hEq⟩ ↦ ⟨hA, hB, hEq.le⟩

variable {P : PolygonalPath x y}

lemma IsSimple.of_cons {P : PolygonalPath b y} (h : (cons a b P).IsSimple) : P.IsSimple :=
  isSimple_cons_iff.mp h |>.2.1

lemma IsSimple.of_append_left {A : PolygonalPath x y} {B : PolygonalPath y z}
    (h : (A.append B).IsSimple) : A.IsSimple := isSimple_append_iff.mp h |>.1

lemma IsSimple.of_append_right {A : PolygonalPath x y} {B : PolygonalPath y z}
    (h : (A.append B).IsSimple) : B.IsSimple := isSimple_append_iff.mp h |>.2.1

@[simp] lemma isSimple_reverse : P.reverse.IsSimple ↔ P.IsSimple := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    rw [reverse, isSimple_append_iff, ih, isSimple_direct, isSimple_cons_iff]
    simp only [toSet_reverse, toSet_direct, ne_eq]
    simp [segment_symm, inter_comm, ne_comm, and_left_comm]

@[simp] lemma isSimple_cast {x' y' : α} (hx : x = x') (hy : y = y') :
    (P.cast hx hy).IsSimple ↔ P.IsSimple := by
  subst x' y'
  rfl

lemma IsSimple.vertices_nodup (h : P.IsSimple) : P.vertices.Nodup := h.1

lemma IsSimple.edges_nodup (h : P.IsSimple) : P.edges.Nodup := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    rw [edges_cons, List.nodup_cons]
    exact ⟨fun hab ↦ ((List.nodup_cons.mp h.1).1 (P.fst_mem_vertices hab)), ih h.of_cons⟩

lemma IsSimple.hasNondegenerateEdges (h : P.IsSimple) : P.HasNondegenerateEdges := by
  induction P with
  | nil => simp
  | cons a b P ih =>
    rw [hasNondegenerateEdges_cons]
    exact ⟨isSimple_cons_iff.mp h |>.1, ih h.of_cons⟩

/-- A simple path with distinct endpoints has at least one segment, and a simple path with equal
endpoints is `nil`. -/
lemma IsSimple.ne (h : P.IsSimple) (hP : 0 < P.length) : x ≠ y := by
  intro hxy
  have hxnot : x ∉ P.vertices.tail := by
    have hv := h.1
    rw [P.vertices_eq_cons] at hv
    exact (List.nodup_cons.mp hv).1
  apply hxnot
  have hy : y ∈ P.vertices.tail := by
    simp [← P.internal_concat hP]
  exact hxy.symm ▸ hy

lemma IsSimple.isTrivial_iff (h : P.IsSimple) : P.IsTrivial ↔ P.length = 0 := by
  refine ⟨fun htriv ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hne
    exact h.ne (Nat.pos_of_ne_zero hne) htriv.first_eq_last
  cases P with
  | nil => simp
  | cons => simp at hzero

/-- A vertex of a simple path lies on the one or two segments incident to it, and no others. -/
lemma IsSimple.mem_segment_iff_of_mem_vertices (h : P.IsSimple) {u : α} (hu : u ∈ P.vertices)
    {s : α × α} (hs : s ∈ P.edges) : u ∈ segment ℝ s.1 s.2 ↔ u = s.1 ∨ u = s.2 := by
  refine ⟨?_, fun hends => hends.elim (fun e => e ▸ left_mem_segment ℝ _ _)
    (fun e => e ▸ right_mem_segment ℝ _ _)⟩
  intro hus
  obtain ⟨A, B, rfl⟩ := P.exists_append_eq_of_mem_vertices hu
  obtain hs | hs := (by simpa using hs)
  -- `hs'` is not inlinable: its ascription is what fixes the implicit `s` in
  -- `mem_reverse_edges`, and without it the argument does not elaborate.
  · have hs' : (s.2, s.1) ∈ A.reverse.edges := mem_reverse_edges.mpr hs
    have hu' : u ∈ segment ℝ s.2 s.1 := by simpa [segment_symm] using hus
    rcases ((show A.reverse.IsSimple from isSimple_reverse.mpr
      (isSimple_append_iff.mp h).1).first_mem_segment) hs' hu' with hsu | hsu
    · exact Or.inr hsu
    exact Or.inl hsu
  exact (isSimple_append_iff.mp h).2.1.first_mem_segment hs hus

/-- A point of a simple path which is not a vertex lies on a unique segment. -/
lemma IsSimple.existsUnique_edge (h : P.IsSimple) {u : α} (hu : u ∈ P.toSet) (huv : u ∉ P.vertices)
    : ∃! s ∈ P.edges, u ∈ segment ℝ s.1 s.2 := by
  have hP : 0 < P.length := by
    by_contra hP
    cases P with
    | nil => exact huv (by simpa using hu)
    | cons => simp at hP
  obtain ⟨s, hs, hus⟩ := P.mem_toSet_iff hP |>.mp hu
  refine ⟨s, ⟨hs, hus⟩, fun t ⟨ht, hut⟩ ↦ by_contra fun hst ↦ ?_⟩
  have hsymm : Std.Symm fun s t : α × α =>
      segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆ ({s.1, s.2} ∩ {t.1, t.2} : Set α) :=
    ⟨fun p q hpq v hv ↦ inter_comm .. ▸ hpq ⟨hv.2, hv.1⟩⟩
  exact huv (((h.2.forall hs ht (fun e => hst e.symm)) ⟨hus, hut⟩).1.elim
    (· ▸ P.fst_mem_vertices hs) (· ▸ P.snd_mem_vertices hs))

@[simp] lemma toSet_eraseDegenerate [DecidableEq α] (P : PolygonalPath x y) :
    P.eraseDegenerate.toSet = P.toSet := by
  induction P with
  | nil => rfl
  | cons a b P ih =>
    by_cases hab : a = b
    · subst b
      simp only [eraseDegenerate_cons_self, ih, toSet_cons, segment_same]
      exact (union_eq_right.mpr (singleton_subset_iff.mpr
        (P.mem_toSet_of_mem_vertices P.first_mem_vertices))).symm
    · simp [eraseDegenerate_cons_of_ne hab, ih]

/-- The last parameter on `[a, b]` whose point belongs to `Q`. The value is `0` if the
contact set is empty. -/
noncomputable def lastContactParameter (Q : PolygonalPath x y) (a b : α) : ℝ :=
  sSup {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Q.toSet}

/-- The point at the last contact parameter along `[a, b]`. -/
noncomputable def lastContactPoint (Q : PolygonalPath x y) (a b : α) : α :=
  AffineMap.lineMap a b (Q.lastContactParameter a b)

private lemma isCompact_contactParameters (Q : PolygonalPath x y) (a b : α) :
    IsCompact {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Q.toSet} := by
  induction Q with
  | nil x => simpa only [toSet_nil, segment_same] using
      isCompact_setOf_lineMap_mem_segment a b x x
  | cons u v Q ih =>
    have heq : {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ (cons u v Q).toSet} =
        {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ segment ℝ u v} ∪
        {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Q.toSet} := by
      ext t
      simp only [toSet_cons, mem_ofPred_eq, mem_union, and_or_left]
    rw [heq]
    exact (isCompact_setOf_lineMap_mem_segment a b u v).union ih

@[simp] lemma lastContactParameter_of_disjoint (Q : PolygonalPath x y) {a b : α}
    (h : Disjoint (segment ℝ a b) Q.toSet) : Q.lastContactParameter a b = 0 := by
  have he : {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Q.toSet} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t ht ↦ h.notMem_of_mem_left (lineMap_mem_segment ℝ a b ht.1) ht.2
  unfold lastContactParameter
  rw [he]
  exact Real.sSup_empty

lemma lastContactParameter_mem_Icc (Q : PolygonalPath x y) (a b : α) :
    Q.lastContactParameter a b ∈ Icc (0 : ℝ) 1 := by
  by_cases hne : {t : ℝ | t ∈ Icc 0 1 ∧ AffineMap.lineMap a b t ∈ Q.toSet}.Nonempty
  · exact ((isCompact_contactParameters Q a b).sSup_mem hne).1
  have he := Set.not_nonempty_iff_eq_empty.mp hne
  unfold lastContactParameter
  rw [he, Real.sSup_empty]
  exact ⟨le_rfl, zero_le_one⟩

lemma lastContactPoint_mem_toSet (Q : PolygonalPath x y) {a b : α}
    (hne : (segment ℝ a b ∩ Q.toSet).Nonempty) :
    Q.lastContactPoint a b ∈ Q.toSet := by
  apply ((isCompact_contactParameters Q a b).sSup_mem ?_).2
  obtain ⟨w, hwab, hwQ⟩ := hne
  obtain ⟨t, ht, rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hwab
  exact ⟨t, ht, hwQ⟩

lemma le_lastContactParameter (Q : PolygonalPath x y) {a b : α} {t : ℝ}
    (ht : t ∈ Icc 0 1) (htQ : AffineMap.lineMap a b t ∈ Q.toSet) :
    t ≤ Q.lastContactParameter a b :=
  le_csSup (isCompact_contactParameters Q a b).bddAbove ⟨ht, htQ⟩

lemma lastContactPoint_mem_segment (Q : PolygonalPath x y) (a b : α) :
    Q.lastContactPoint a b ∈ segment ℝ a b :=
  lineMap_mem_segment ℝ a b (Q.lastContactParameter_mem_Icc a b)

lemma lastContactPoint_mem (Q : PolygonalPath x y) {a b : α}
    (hne : (segment ℝ a b ∩ Q.toSet).Nonempty) :
    Q.lastContactPoint a b ∈ segment ℝ a b ∩ Q.toSet :=
  ⟨Q.lastContactPoint_mem_segment a b, Q.lastContactPoint_mem_toSet hne⟩

/-- After the last contact, the segment has no further point in the path. -/
lemma segment_lastContactPoint_inter (Q : PolygonalPath x y) {a b : α}
    (hne : (segment ℝ a b ∩ Q.toSet).Nonempty) :
    segment ℝ b (Q.lastContactPoint a b) ∩ Q.toSet = {Q.lastContactPoint a b} := by
  apply subset_antisymm
  · have hmIcc := Q.lastContactParameter_mem_Icc a b
    intro w hw
    have himage : segment ℝ b (Q.lastContactPoint a b) =
        AffineMap.lineMap a b '' Icc (Q.lastContactParameter a b) 1 := by
      calc
        segment ℝ b (Q.lastContactPoint a b) =
            segment ℝ (AffineMap.lineMap a b 1) (Q.lastContactPoint a b) := by simp
        _ = AffineMap.lineMap a b '' segment ℝ 1 (Q.lastContactParameter a b) :=
          (image_segment ℝ (AffineMap.lineMap a b) 1 (Q.lastContactParameter a b)).symm
        _ = AffineMap.lineMap a b '' Icc (Q.lastContactParameter a b) 1 := by
          rw [segment_symm, segment_eq_Icc hmIcc.2]
    rw [himage] at hw
    obtain ⟨t, ht, rfl⟩ := hw.1
    have ht' : t = Q.lastContactParameter a b :=
      (Q.le_lastContactParameter ⟨hmIcc.1.trans ht.1, ht.2⟩ hw.2).antisymm ht.1
    simp [ht', lastContactPoint]
  exact singleton_subset_iff.mpr
    ⟨right_mem_segment ℝ _ _, Q.lastContactPoint_mem_toSet hne⟩

lemma lastContactPoint_mem_from_source (Q : PolygonalPath x y) (a : α) :
    Q.lastContactPoint x a ∈ segment ℝ x a ∩ Q.toSet :=
  Q.lastContactPoint_mem ⟨x, left_mem_segment ℝ x a,
    Q.mem_toSet_of_mem_vertices Q.first_mem_vertices⟩

section Break

variable {P : PolygonalPath x y} {a : α} (ha : a ∈ P.toSet)

/-! ### Cutting at, and inserting, a point of the image -/

/-- Split `P` at an arbitrary point `a` of its image, inserting `a` as a vertex of both halves.
Unlike `exists_append_eq_of_mem_vertices` this creates a new vertex, so
`(P.breakAt ha).1.append (P.breakAt ha).2` is `P.subdivide ha`, not `P`. -/
noncomputable def breakAt {x y : α} (P : PolygonalPath x y) {a} (ha : a ∈ P.toSet) :
    PolygonalPath x a × PolygonalPath a y :=
  match P with
  | .nil x => by
    obtain rfl : a = x := ha
    exact (nil _, nil _)
  | .cons u v vs => by
    if hau : a = u then
      subst a
      exact (nil u, cons u v vs)
    else if hauv : a ∈ openSegment ℝ u v then
      exact (direct u a, cons a v vs)
    else
      let P' := vs.breakAt (((mem_toSet_cons_iff.mp ha).resolve_left hau).resolve_left hauv)
      exact (cons u v P'.1, P'.2)

@[simp] lemma breakAt_source (P : PolygonalPath x y) (hx : x ∈ P.toSet) :
    P.breakAt hx = (nil x, P) := by
  cases P with
  | nil => rfl
  | cons => simp [breakAt]

/-- `P` with the point `a` of its image inserted as a vertex. -/
noncomputable def subdivide {x y : α} (P : PolygonalPath x y) {a} (ha : a ∈ P.toSet) :
    PolygonalPath x y := (P.breakAt ha).1.append (P.breakAt ha).2


@[simp] lemma breakAt_toSet_union : (P.breakAt ha).1.toSet ∪ (P.breakAt ha).2.toSet = P.toSet := by
  induction P with
  | nil x =>
    simp only [toSet_nil, mem_singleton_iff] at ha
    subst a
    simp [breakAt]
  | @cons u v y P ih =>
    rw [breakAt]
    split
    next hau =>
      subst a
      simp [left_mem_segment]
    next hau =>
      split
      next hauv =>
        simp only [toSet_direct, toSet_cons]
        rw [← union_assoc, segment_union_eq_segment (openSegment_subset_segment ℝ u v hauv)]
      next hauv =>
        simp only [toSet_cons]
        rw [union_assoc, ih]

@[simp] lemma toSet_subdivide : (P.subdivide ha).toSet = P.toSet := by
  rw [subdivide, toSet_append, breakAt_toSet_union]

lemma mem_vertices_subdivide : a ∈ (P.subdivide ha).vertices := by
  rw [subdivide, append_vertices]
  exact List.mem_append_left _ (P.breakAt ha).1.last_mem_vertices

private lemma breakAt_length_sum_le {P : PolygonalPath x y} {a : α} (ha : a ∈ P.toSet) :
    (P.breakAt ha).1.length + (P.breakAt ha).2.length ≤ P.length + 1 := by
  induction P with
  | nil x =>
    simp only [toSet_nil, mem_singleton_iff] at ha
    subst a
    simp [breakAt]
  | @cons u v y P ih =>
    rw [breakAt]
    split
    next hau =>
      subst a
      simp
    next hau =>
      split
      next hauv =>
        simp only [length_direct, length_cons]
        omega
      next hauv =>
        have hle := ih (((mem_toSet_cons_iff.mp ha).resolve_left hau).resolve_left hauv)
        simp only [length_cons]
        omega

lemma subdivide_length_le : (P.subdivide ha).length ≤ P.length + 1 := by
  simpa [subdivide] using breakAt_length_sum_le ha

lemma vertices_subset_vertices_subdivide : {u | u ∈ P.vertices}
    ⊆ {u | u ∈ (P.subdivide ha).vertices} := by
  intro w hw
  induction P with
  | nil x =>
    simp only [toSet_nil, mem_singleton_iff] at ha
    subst a
    simpa [subdivide, breakAt] using hw
  | @cons u v y P ih =>
    rw [subdivide, breakAt]
    split
    next hau =>
      subst a
      simpa using hw
    next hau =>
      split
      next hauv =>
        simp only [vertices_cons, mem_cons, append_vertices, vertices_direct, tail_cons,
          mem_append] at hw ⊢
        obtain hw | hw := hw
        · exact Or.inl (Or.inl hw)
        exact Or.inr hw
      next hauv =>
        simp only [vertices_cons, mem_cons, append_vertices] at hw ⊢
        obtain rfl | hw := hw
        · simp
        apply List.mem_cons_of_mem
        simpa [subdivide] using ih
          (((mem_toSet_cons_iff.mp ha).resolve_left hau).resolve_left hauv) hw

/-- Subdividing does not change simplicity. -/
@[simp] lemma isSimple_subdivide_iff : (P.subdivide ha).IsSimple ↔ P.IsSimple := by
  induction P with
  | nil x =>
    simp only [toSet_nil, mem_singleton_iff] at ha
    subst a
    simp [subdivide, breakAt]
  | @cons u v y P ih =>
    rw [subdivide, breakAt]
    split
    next hau =>
      subst a
      simp
    next hau =>
      split
      next hauv =>
        have hua : u ≠ a := fun h => hau h.symm
        have huv : u ≠ v := ne_of_mem_openSegment_of_ne hua hauv
        have hav : a ≠ v := (ne_of_mem_openSegment_right huv hauv).symm
        have key := segment_split_inter_subset_iff (S := P.toSet) (T := (∅ : Set α)) hua hauv
          (empty_subset _)
        simp only [insert_empty_eq] at key
        simp only [direct_append, isSimple_cons_iff, toSet_cons]
        exact ⟨fun ⟨_, ⟨_, hP, hpb⟩, hap⟩ ↦ ⟨huv, hP, key.1 ⟨hap, hpb⟩⟩,
          fun ⟨_, hP, hab⟩ ↦ ⟨hua, ⟨hav, hP, (key.2 hab).2⟩, (key.2 hab).1⟩⟩
      next hauv =>
        have ha' : a ∈ P.toSet := ((mem_toSet_cons_iff.mp ha).resolve_left hau).resolve_left hauv
        change (cons u v (P.subdivide ha')).IsSimple ↔ (cons u v P).IsSimple
        rw [isSimple_cons_iff, ih ha', toSet_subdivide]
        exact (isSimple_cons_iff (a := u) (b := v) (P := P)).symm

/-- Cutting a simple path at a point of its image gives two simple paths meeting only at that
point. This is the open version of the "two arcs" decomposition of a simple closed curve. -/
lemma IsSimple.breakAt (h : P.IsSimple) (ha : a ∈ P.toSet) :
    (P.breakAt ha).1.IsSimple ∧ (P.breakAt ha).2.IsSimple ∧
      (P.breakAt ha).1.toSet ∩ (P.breakAt ha).2.toSet = {a} := by
  simpa only [subdivide, isSimple_append_iff'] using ((isSimple_subdivide_iff ha).mpr h)

end Break

/-- Traverse a closed path from a point of its image, following the suffix and then the prefix. -/
noncomputable def rebase (P : PolygonalPath x x) {a : α} (ha : a ∈ P.toSet) :
    PolygonalPath a a := (P.breakAt ha).2.append (P.breakAt ha).1

lemma rebase_eq (P : PolygonalPath x x) {a : α} (ha : a ∈ P.toSet) :
    P.rebase ha = (P.breakAt ha).2.append (P.breakAt ha).1 := rfl

@[simp] lemma toSet_rebase (P : PolygonalPath x x) {a : α} (ha : a ∈ P.toSet) :
    (P.rebase ha).toSet = P.toSet := by
  rw [rebase, toSet_append, union_comm, breakAt_toSet_union]

@[simp] lemma rebase_source (P : PolygonalPath x x) (hx : x ∈ P.toSet) :
    P.rebase hx = P := by simp [rebase]

@[simp] lemma rebase_nil (x : α) (ha : a ∈ (nil x).toSet) :
    (nil x).rebase ha = (nil x).cast ha.symm ha.symm := by
  obtain rfl : a = x := ha
  simp [rebase, breakAt]

open Classical in
/-- Extract a simple arc by structural recursion. Simplify the tail, cut it at its last
contact with the initial segment, and prepend the remaining part of that segment. Equal
consecutive endpoints are removed, and a nil tail gives a direct path. -/
noncomputable def simpleArc : ∀ {x y : α}, PolygonalPath x y → PolygonalPath x y
  | _, _, nil x => nil x
  | _, _, cons a b P =>
    if hab : a = b then P.simpleArc.cast hab.symm rfl else
      match (generalizing := false) P.simpleArc with
      | nil _ => direct a b
      | cons b c Q =>
        let R := cons b c Q
        let q := R.lastContactPoint b a
        let B := (R.breakAt (R.lastContactPoint_mem_from_source a).2).2
        if hqa : q = a then B.cast hqa rfl else cons a q B

@[simp] lemma simpleArc_nil (x : α) : (nil x).simpleArc = nil x := rfl

@[simp] lemma simpleArc_cons_self (P : PolygonalPath x y) :
    (cons x x P).simpleArc = P.simpleArc := by simp [simpleArc]

open Classical in
lemma simpleArc_cons_of_ne (hab : a ≠ b) (P : PolygonalPath b y) :
    (cons a b P).simpleArc = match (generalizing := false) P.simpleArc with
      | nil _ => direct a b
      | cons b c Q =>
        let R := cons b c Q
        let q := R.lastContactPoint b a
        let B := (R.breakAt (R.lastContactPoint_mem_from_source a).2).2
        if hqa : q = a then B.cast hqa rfl else cons a q B := by
  conv_lhs => unfold simpleArc
  rw [dite_eq_right hab]

@[simp] lemma simpleArc_direct_of_ne (hxy : x ≠ y) :
    (direct x y).simpleArc = direct x y := by simp [direct, simpleArc, hxy]

private lemma simpleArc_properties (P : PolygonalPath x y) :
    P.simpleArc.IsSimple ∧ P.simpleArc.toSet ⊆ P.toSet := by
  classical
  induction P with
  | nil x => exact ⟨isSimple_nil x, subset_rfl⟩
  | @cons a b y P ih =>
    obtain ⟨hQ, hQP⟩ := ih
    by_cases hab : a = b
    · subst b
      rw [simpleArc_cons_self]
      exact ⟨hQ, hQP.trans subset_union_right⟩
    rw [simpleArc_cons_of_ne hab]
    generalize hdef : P.simpleArc = Q at *
    cases Q with
    | nil => exact ⟨isSimple_direct.mpr hab, by rw [toSet_direct]; exact subset_union_left⟩
    | @cons b c y Q =>
      let R : PolygonalPath b y := cons b c Q
      have hne : (segment ℝ b a ∩ R.toSet).Nonempty :=
        ⟨b, left_mem_segment ℝ b a, R.mem_toSet_of_mem_vertices R.first_mem_vertices⟩
      let q := R.lastContactPoint b a
      have hq := R.lastContactPoint_mem_from_source a
      let B : PolygonalPath q y := (R.breakAt hq.2).2
      have hB : B.IsSimple := (hQ.breakAt hq.2).2.1
      have hBR : B.toSet ⊆ R.toSet :=
        (breakAt_toSet_union (P := R) (ha := hq.2)) ▸ subset_union_right
      change (if hqa : q = a then B.cast hqa rfl else cons a q B).IsSimple ∧
        (if hqa : q = a then B.cast hqa rfl else cons a q B).toSet ⊆ _
      split
      next hqa =>
        exact ⟨(isSimple_cast _ _).mpr hB,
          by rw [toSet_cast]; exact hBR.trans (hQP.trans subset_union_right)⟩
      next hqa =>
        refine ⟨isSimple_cons_iff.mpr ⟨Ne.symm hqa, hB, ?_⟩, ?_⟩
        · exact fun w hw ↦ (R.segment_lastContactPoint_inter hne).subset ⟨hw.1, hBR hw.2⟩
        rw [toSet_cons, toSet_cons]
        apply union_subset
        · have hqS : q ∈ segment ℝ a b := by simpa only [segment_symm] using hq.1
          exact (segment_union_eq_segment hqS) ▸ subset_union_left.trans subset_union_left
        exact hBR.trans (hQP.trans subset_union_right)

@[simp] lemma simpleArc_closed (P : PolygonalPath x x) : P.simpleArc = nil x := by
  apply eq_nil_of_length_eq_zero
  by_contra hlen
  exact (simpleArc_properties P).1.ne (Nat.pos_of_ne_zero hlen) rfl

lemma isSimple_simpleArc (P : PolygonalPath x y) : P.simpleArc.IsSimple :=
  (simpleArc_properties P).1

lemma IsSimple.simpleArc_eq {P : PolygonalPath x y} (hP : P.IsSimple) : P.simpleArc = P := by
  classical
  induction P with
  | nil => rfl
  | @cons a b y P ih =>
    obtain ⟨hab, hP, hmeet⟩ := isSimple_cons_iff.mp hP
    rw [simpleArc_cons_of_ne hab, ih hP]
    cases P with
    | nil => rfl
    | @cons b c y Q =>
      let R := cons b c Q
      have hq : R.lastContactPoint b a = b := by
        have h := R.lastContactPoint_mem_from_source a
        exact hmeet ⟨by simpa only [segment_symm] using h.1, h.2⟩
      have hcut {q : α} (hq : q = b) (hmem : q ∈ R.toSet) :
          HEq (R.breakAt hmem).2 R := by
        subst q
        rw [breakAt_source]
      change (if hqa : R.lastContactPoint b a = a then
        ((R.breakAt (R.lastContactPoint_mem_from_source a).2).2).cast hqa rfl else
        cons a (R.lastContactPoint b a) (R.breakAt (R.lastContactPoint_mem_from_source a).2).2) = _
      simp [hq, hab.symm]
      exact hcut hq _

@[simp] lemma simpleArc_eq_self_iff (P : PolygonalPath x y) :
    P.simpleArc = P ↔ P.IsSimple :=
  ⟨fun h ↦ h ▸ P.isSimple_simpleArc, IsSimple.simpleArc_eq⟩

@[simp] lemma simpleArc_idempotent (P : PolygonalPath x y) :
    P.simpleArc.simpleArc = P.simpleArc := P.isSimple_simpleArc.simpleArc_eq

lemma toSet_simpleArc_subset (P : PolygonalPath x y) : P.simpleArc.toSet ⊆ P.toSet :=
  (simpleArc_properties P).2

end Segments

/-! ### The parametrization -/

section Path

variable [AddCommGroup α] [Module ℝ α] [TopologicalSpace α] [ContinuousSMul ℝ α] [ContinuousAdd α]

/-- The path traversing the segments of `P` in order. A final segment is traversed on all of
`[0,1]`, so that the parametrization of a path with at least one segment is never eventually
constant. The parametrization is an implementation detail: only the topological interface below
should depend on it. -/
noncomputable def toPath : ∀ {x y : α}, PolygonalPath x y → Path x y
  | _, _, nil x => Path.refl x
  | _, _, cons x w (nil _) => Path.segment x w
  | _, _, cons x w as => (Path.segment x w).trans as.toPath

@[simp] lemma toPath_nil (x : α) : (nil x).toPath = Path.refl x := rfl

@[simp] lemma toPath_direct (x y : α) : (direct x y).toPath = Path.segment x y := rfl

lemma toPath_cons {P : PolygonalPath b c} (h : 0 < P.length) :
    (cons a b P).toPath = (Path.segment a b).trans P.toPath := by
  cases P with
  | nil => simp at h
  | cons => rfl

variable (P : PolygonalPath x y) (Q : PolygonalPath y z)

/-- The interface between the combinatorial `toSet` and the parametrization. -/
@[simp] lemma toSet_eq_range_toPath : P.toSet = range P.toPath := by
  induction P with
  | nil => simp [toPath, Path.refl_range]
  | cons a b P ih =>
    cases P with
    | nil => simp [toPath, Path.range_segment, right_mem_segment]
    | cons b c P =>
      simp only [toSet_cons, toPath, Path.trans_range, Path.range_segment]
      conv_rhs => rw [← ih]
      rw [toSet_cons]

lemma isConnected_toSet : IsConnected P.toSet :=
  P.toSet_eq_range_toPath.symm ▸ isConnected_range P.toPath.continuous

-- `IsTopologicalAddGroup α` subsumes the section's `[ContinuousAdd α]`, which `toPath` needs;
-- omitting it here is what a `set_option linter.overlappingInstances false` would otherwise hide.
omit [ContinuousAdd α] in
lemma isCompact_toSet [IsTopologicalAddGroup α] : IsCompact P.toSet :=
  P.toSet_eq_range_toPath.symm ▸ isCompact_range P.toPath.continuous

omit [ContinuousAdd α] in
lemma isClosed_toSet [IsTopologicalAddGroup α] [T2Space α] : IsClosed P.toSet :=
  P.isCompact_toSet.isClosed

lemma toSet_infinite_of_nontrivial [T1Space α] (h : P.toSet.Nontrivial) : P.toSet.Infinite :=
  P.isConnected_toSet.isPreconnected.infinite_of_nontrivial h

lemma isTrivial_iff_toSet_eq_singleton [T1Space α] : P.IsTrivial ↔ P.toSet = {x} := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · induction P with
    | nil => simp
    | cons a b P ih =>
      obtain rfl : b = a := h b (by simp [P.first_mem_vertices])
      rw [toSet_cons, segment_same, ih h.of_cons]
      simp
  have hz' := P.mem_toSet_of_mem_vertices hz
  rw [h] at hz'
  simpa using hz'

/-- Simplicity is injectivity of the parametrization, except that `nil` is simple while its
parametrization is constant. -/
lemma injective_toPath_iff : Injective P.toPath ↔ P.IsSimple ∧ 0 < P.length := by
  induction P with
  | nil x =>
    simp only [toPath_nil, isSimple_nil, length_nil, lt_self_iff_false, and_false, iff_false]
    intro h
    simpa using (h (a₁ := (0 : I)) (a₂ := 1))
  | @cons a b y P ih =>
    cases P with
    | nil =>
      change Injective (Path.segment a b) ↔ (direct a b).IsSimple ∧ 0 < (direct a b).length
      simp only [isSimple_direct, length_direct, Nat.lt_one_iff, and_true]
      exact ⟨fun h hab => by
        subst b
        exact zero_ne_one (h (a₁ := (0 : I)) (a₂ := 1) (by simp)), Path.segment_injective_of_ne⟩
    | @cons b c y P =>
      let Q : PolygonalPath b y := cons b c P
      change Injective ((Path.segment a b).trans Q.toPath) ↔
        (cons a b Q).IsSimple ∧ 0 < (cons a b Q).length
      rw [Path.trans_injective_iff]
      refine ⟨fun ⟨hseg, hQinj, hdj⟩ ↦ ?_, fun ⟨hsimple, hlen⟩ ↦ ?_⟩
      · obtain ⟨hQ, hQlen⟩ := ih.mp hQinj
        refine ⟨isSimple_cons_iff.mpr ⟨fun hab ↦ ?_, hQ, fun u hu ↦ ?_⟩, by simp⟩
        · subst b
          exact zero_ne_one (hseg (a₁ := (0 : I)) (a₂ := 1) (by simp))
        by_contra hub
        have huS : u ∈ range (Path.segment a b) := by
          rw [Path.range_segment]
          exact hu.1
        have huQ : u ∈ range Q.toPath := Q.toSet_eq_range_toPath ▸ hu.2
        exact hdj.notMem_of_mem_left ⟨huS, hub⟩ huQ
      obtain ⟨hab, hQ, hinter⟩ := isSimple_cons_iff.mp hsimple
      have hQlen : 0 < Q.length := by simp [Q]
      refine ⟨Path.segment_injective_of_ne hab, ih.mpr ⟨hQ, hQlen⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro u ⟨huS, hub⟩ huQ
      have huS' : u ∈ segment ℝ a b := by
        rw [← Path.range_segment]
        exact huS
      exact hub (hinter ⟨huS', (Q.toSet_eq_range_toPath.symm ▸ huQ)⟩)

/-! ### Cutting at a point, analytically -/

variable {P : PolygonalPath x y}

/-- The two pieces of `IsSimple.breakAt` are the two *parameter* halves of `P.toPath`.

`IsSimple.breakAt` identifies the pieces combinatorially. Injectivity of `toPath` identifies their
images with the two parameter intervals cut at `t₀`. -/
lemma IsSimple.toSet_breakAt_eq [T2Space P.toSet] (hP : P.IsSimple)
    (ha : a ∈ P.toSet) {t₀ : I} (ht₀ : P.toPath t₀ = a) :
    (P.breakAt ha).1.toSet = P.toPath '' Set.Icc (0 : I) t₀ ∧
    (P.breakAt ha).2.toSet = P.toPath '' Set.Icc t₀ (1 : I) := by
  by_cases hlen : 0 < P.length
  swap
  · cases P with
    | nil =>
      have hza : a = x := ha
      subst a
      change ({x} : Set α) = (fun _ : I ↦ x) '' Icc 0 t₀ ∧
        ({x} : Set α) = (fun _ : I ↦ x) '' Icc t₀ 1
      constructor
      · ext z
        simp
      · ext z
        simp only [mem_singleton_iff, mem_image]
        exact ⟨fun h ↦ ⟨t₀, ⟨le_rfl, unitInterval.le_one'⟩, h.symm⟩,
          fun ⟨_, _, h⟩ ↦ h.symm⟩
    | cons => simp at hlen
  have : T2Space (range P.toPath) := P.toSet_eq_range_toPath ▸ ‹T2Space P.toSet›
  have hinj : Function.Injective P.toPath := (injective_toPath_iff P).mpr ⟨hP, hlen⟩
  obtain ⟨_, _, hAB⟩ := hP.breakAt ha
  have hunion := P.breakAt_toSet_union (ha := ha)
  have hAsub : (P.breakAt ha).1.toSet ⊆ Set.range P.toPath := by
    rw [← P.toSet_eq_range_toPath, ← hunion]
    exact Set.subset_union_left
  have hBsub : (P.breakAt ha).2.toSet ⊆ Set.range P.toPath := by
    rw [← P.toSet_eq_range_toPath, ← hunion]
    exact Set.subset_union_right
  have hA : P.toPath '' Set.Icc (0 : I) t₀ ⊆ (P.breakAt ha).1.toSet :=
    Path.image_Icc_subset_of_isConnected hinj (P.breakAt ha).1.isConnected_toSet hAsub
      (by simp [Path.source]) (by simp [ht₀])
  have hB : P.toPath '' Set.Icc t₀ (1 : I) ⊆ (P.breakAt ha).2.toSet :=
    Path.image_Icc_subset_of_isConnected hinj (P.breakAt ha).2.isConnected_toSet hBsub
      (by simp [ht₀]) (by simp [Path.target])
  refine ⟨subset_antisymm ?_ hA, subset_antisymm ?_ hB⟩
  · intro w hw
    obtain ⟨t, rfl⟩ : w ∈ Set.range P.toPath := by
      exact P.toSet_eq_range_toPath ▸ show w ∈ P.toSet from hunion ▸ Or.inl hw
    refine ⟨t, ⟨bot_le, ?_⟩, rfl⟩
    by_contra ht
    have ht' : t₀ < t := lt_of_not_ge ht
    have hinter : P.toPath t ∈ (P.breakAt ha).1.toSet ∩ (P.breakAt ha).2.toSet :=
      ⟨hw, hB ⟨t, ⟨ht'.le, le_top⟩, rfl⟩⟩
    rw [hAB, Set.mem_singleton_iff] at hinter
    exact ht'.ne' (hinj (hinter.trans ht₀.symm))
  intro w hw
  obtain ⟨t, rfl⟩ : w ∈ Set.range P.toPath :=
    P.toSet_eq_range_toPath ▸ show w ∈ P.toSet from hunion ▸ Or.inr hw
  refine ⟨t, ⟨?_, le_top⟩, rfl⟩
  by_contra ht
  have ht' : t < t₀ := lt_of_not_ge ht
  have hinter : P.toPath t ∈ (P.breakAt ha).1.toSet ∩ (P.breakAt ha).2.toSet :=
    ⟨hA ⟨t, ⟨bot_le, ht'.le⟩, rfl⟩, hw⟩
  rw [hAB, Set.mem_singleton_iff] at hinter
  exact ht'.ne (hinj (hinter.trans ht₀.symm))

omit [ContinuousAdd α] in
/-- Locally, a simple path looks like the unique segment through the given point. This is the local
structure lemma the Jordan curve argument runs on; only the uniqueness of the segment is used, so it
is stated for that hypothesis. -/
lemma exists_nhds_inter_toSet_eq [IsTopologicalAddGroup α] [T2Space α] {s : α × α}
    (h : ∃! s ∈ P.edges, a ∈ segment ℝ s.1 s.2) (hs : s ∈ P.edges) (has : a ∈ segment ℝ s.1 s.2) :
    ∃ U ∈ nhds a, U ∩ P.toSet = U ∩ segment ℝ s.1 s.2 := by
  let T : Set (α × α) := {t | t ∈ P.edges ∧ t ≠ s}
  let K : Set α := ⋃ t ∈ T, segment ℝ t.1 t.2
  have hK : IsClosed K := by
    apply (((show T.Finite from P.edges.finite_toSet.subset fun t ht
      => ht.1).isCompact_biUnion) fun t _ => isCompact_segment
      t.1 t.2).isClosed
  have haK : a ∉ K := by
    intro haK
    simp only [K, mem_iUnion] at haK
    obtain ⟨t, ht, hat⟩ := haK
    have hts : t = s := h.unique ⟨ht.1, hat⟩ ⟨hs, has⟩
    exact ht.2 hts
  refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds haK, (Set.ext (fun w ↦ ⟨fun ⟨hwK, hwP⟩ ↦ ?_, ?_⟩))⟩
  · have hPpos : 0 < P.length := by
      exact P.edges_length ▸ List.length_pos_of_ne_nil (ne_nil_of_mem hs)
    obtain ⟨t, ht, hwt⟩ := (P.mem_toSet_iff hPpos).mp hwP
    refine ⟨hwK, ?_⟩
    by_cases hts : t = s
    · simpa [hts] using hwt
    exfalso
    exact hwK (by
      simp only [K, mem_iUnion]
      exact ⟨t, ⟨ht, hts⟩, hwt⟩)
  exact fun ⟨hwK, hws⟩ ↦ ⟨hwK, P.segment_subset_toSet hs hws⟩

end Path

/-- If a finite set of parameter cuts separates a path into polygonal pieces, its whole range
is represented by a polygonal path with the same endpoints. -/
lemma _root_.Path.exists_polygonalPath_of_finite_cuts [TopologicalSpace α] [AddCommGroup α]
    [Module ℝ α] (γ : Path x y) {F : Set I} (hF : F.Finite) (hpieces : ∀ s t, s < t →
      (∀ u ∈ Ioo s t, u ∉ F) → ∃ Q : PolygonalPath (γ s) (γ t), Q.toSet = range (γ.subpath s t)) :
    ∃ Q : PolygonalPath x y, Q.toSet = range γ := by
  let R (s t : I) := ∃ Q : PolygonalPath (γ s) (γ t), Q.toSet = γ '' Icc s t
  have hjoin : ∀ s u t, s < u → u < t → R s u → R u t → R s t := by
    refine fun s u t hsu hut ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A.append B, ?_⟩
    rw [PolygonalPath.toSet_append, hA, hB, ← image_union, Icc_union_Icc_eq_Icc hsu.le hut.le]
  obtain ⟨Q, hQ⟩ : R 0 1 := by
    refine hF.toFinset.interval_induction hjoin zero_lt_one fun s t _ hst _ _ _ hcut ↦ ?_
    obtain ⟨Q, hQ⟩ := hpieces s t hst (fun u hu huF ↦ hcut u (hF.mem_toFinset.mpr huF) hu)
    exact ⟨Q, hQ.trans (γ.range_subpath_of_le _ _ hst.le)⟩
  refine ⟨Q.cast γ.source γ.target, ?_⟩
  simpa only [PolygonalPath.toSet_cast, unitInterval.Icc_eq_univ, image_univ] using hQ

/-! ### First and last edges of a path -/

section Edges

variable {x y : α}

/-! The first and last edges of a path are determined by its vertex list; `firstTip` and `lastTip`
name their nontrivial endpoints. -/

/-- The far end of the first segment: the second vertex of `P`. Junk (namely `x`) when `P = nil x`,
which `mem_edges_firstTip` excludes by `0 < P.length`. -/
def firstTip : ∀ {x y : α}, PolygonalPath x y → α
  | _, _, nil x => x
  | _, _, cons _ b _ => b

/-- The near end of the last segment: the penultimate vertex of `P`. Junk (namely `y`) when
`P = nil y`. -/
def lastTip (P : PolygonalPath x y) : α := P.reverse.firstTip

@[simp] lemma firstTip_nil (x : α) : (nil x).firstTip = x := rfl

@[simp] lemma firstTip_cons (a b : α) (P : PolygonalPath b c) : (cons a b P).firstTip = b := rfl

@[simp] lemma lastTip_nil (x : α) : (nil x).lastTip = x := rfl

@[simp] lemma firstTip_direct (x y : α) : (direct x y).firstTip = y := rfl

@[simp] lemma lastTip_reverse (P : PolygonalPath x y) : P.reverse.lastTip = P.firstTip := by
  rw [lastTip, reverse_reverse]

lemma firstTip_reverse (P : PolygonalPath x y) : P.reverse.firstTip = P.lastTip := rfl

/-- Casting does not change the tips. -/
@[simp] lemma firstTip_cast {x y x' y' : α} (P : PolygonalPath x y) (hx : x = x') (hy : y = y') :
    (P.cast hx hy).firstTip = P.firstTip := by
  subst hx hy
  rfl

@[simp] lemma lastTip_cast {x y x' y' : α} (P : PolygonalPath x y) (hx : x = x') (hy : y = y') :
    (P.cast hx hy).lastTip = P.lastTip := by
  subst hx hy
  rfl

lemma firstTip_append {A : PolygonalPath x y} {B : PolygonalPath y z} (h : 0 < A.length) :
    (A.append B).firstTip = A.firstTip := by
  cases A with
  | nil => simp at h
  | cons => rfl

/-- The last tip of a cons is the last tip of the tail, once the tail has a segment.
Without the length hypothesis this fails: `lastTip (direct a b) = a ≠ b = lastTip (nil b)`. -/
lemma lastTip_cons {a b c : α} {Q : PolygonalPath b c} (h : 0 < Q.length) :
    (cons a b Q).lastTip = Q.lastTip := by
  rw [lastTip, reverse, firstTip_append (by simpa using h), lastTip]

/-- The first edge of a path of positive length is `(x, P.firstTip)`. -/
@[grind →]
lemma mem_edges_firstTip {x y : α} {P : PolygonalPath x y} (h : 0 < P.length) :
    (x, P.firstTip) ∈ P.edges := by
  cases P with
  | nil => simp at h
  | cons _ b Q => simp

/-- The last edge of a path of positive length is `(P.lastTip, y)`. -/
@[grind →]
lemma mem_edges_lastTip {x y : α} {P : PolygonalPath x y} (h : 0 < P.length) :
    (P.lastTip, y) ∈ P.edges :=
  mem_reverse_edges.mp (mem_edges_firstTip (P := P.reverse) (by simpa using h))

@[simp, grind =]
lemma edges_cast {x y x' y' : α} (P : PolygonalPath x y) (hx : x = x') (hy : y = y') :
    (P.cast hx hy).edges = P.edges := by
  subst hx hy
  rfl

/-- Casting the right factor of an append agrees with casting the append. -/
@[grind =]
lemma append_cast_right {x p y : α} (A : PolygonalPath x p) (B : PolygonalPath p y) (heq : y = x) :
    (A.append B).cast rfl heq = A.append (B.cast rfl heq) := by
  induction heq
  rfl

end Edges

/-! ### The edge of a simple path through one of its endpoints -/

section SimpleEdge

variable [AddCommGroup α] [Module ℝ α]

/-- The first segment of a path lies in its traced set. -/
lemma segment_firstTip_subset_toSet {x y : α} (P : PolygonalPath x y) (h : 0 < P.length) :
    segment ℝ x P.firstTip ⊆ P.toSet :=
  P.segment_subset_toSet (mem_edges_firstTip h)

/-- The last segment of a path lies in it. -/
lemma segment_lastTip_subset_toSet {x y : α} (P : PolygonalPath x y) (h : 0 < P.length) :
    segment ℝ P.lastTip y ⊆ P.toSet :=
  P.segment_subset_toSet (mem_edges_lastTip h)

/-- In a simple path of positive length the first tip is not the first vertex. -/
lemma IsSimple.firstTip_ne {x y : α} {P : PolygonalPath x y} (hP : P.IsSimple) (h : 0 < P.length) :
    P.firstTip ≠ x := by
  cases P with
  | nil => simp at h
  | cons a b Q =>
    exact fun hba ↦ (List.nodup_cons.mp hP.vertices_nodup).1 (hba ▸ Q.first_mem_vertices)

/-- In a simple path of positive length the last tip is not the last vertex. -/
lemma IsSimple.lastTip_ne {x y : α} {P : PolygonalPath x y} (hP : P.IsSimple) (h : 0 < P.length) :
    P.lastTip ≠ y :=
  (isSimple_reverse.mpr hP).firstTip_ne (by simpa using h)

/-- In a simple path, the only edge whose segment contains the first vertex is the first
edge. -/
@[grind →]
lemma eq_first_edge_of_mem_segment {p y : α} {B : PolygonalPath p y} (hB : B.IsSimple) {b : α}
    (hb : (p, b) ∈ B.edges) {s : α × α} (hs : s ∈ B.edges) (hps : p ∈ segment ℝ s.1 s.2) :
    s = (p, b) := by
  cases hBcases : B with
  | nil => simp [hBcases] at hb
  | cons _ c Q =>
    have hBsimp : (cons p c Q).IsSimple := hBcases ▸ hB
    obtain ⟨hpc, hQ, hmeet⟩ := isSimple_cons_iff.mp hBsimp
    have hb_mem : (p, b) ∈ (p, c) :: Q.edges := by
      simpa [hBcases, edges_cons] using hb
    obtain rfl : b = c := by
      obtain heq | hbQ := List.mem_cons.mp hb_mem
      · exact (Prod.mk.inj heq).2
      exact ((List.nodup_cons.mp hBsimp.1).1 (Q.fst_mem_vertices hbQ)).elim
    have hs_mem : s ∈ (p, b) :: Q.edges := by
      simpa [hBcases, edges_cons] using hs
    exact (List.mem_cons.mp hs_mem).resolve_right fun hsQ ↦
      hpc <| mem_singleton_iff.mp <| hmeet ⟨left_mem_segment ℝ p b,
      Q.segment_subset_toSet hsQ hps⟩

/-- In a simple path, the only edge whose segment contains the last vertex is the last edge. -/
@[grind →]
lemma eq_last_edge_of_mem_segment {x p : α} {A : PolygonalPath x p} (hA : A.IsSimple) {a : α}
    (ha : (a, p) ∈ A.edges) {s : α × α} (hs : s ∈ A.edges) (hps : p ∈ segment ℝ s.1 s.2) :
    s = (a, p) := by
  have hps' : p ∈ segment ℝ s.swap.1 s.swap.2 := by
    show p ∈ segment ℝ s.2 s.1
    rwa [segment_symm]
  simpa using congrArg Prod.swap (eq_first_edge_of_mem_segment (isSimple_reverse.mpr hA)
    (mem_reverse_edges.mpr ha) (mem_reverse_edges.mpr (by rwa [Prod.swap_swap])) hps')

end SimpleEdge

section Metric
variable [MetricSpace α] [AddCommGroup α] [Module ℝ α] [IsTopologicalAddGroup α]
  [ContinuousSMul ℝ α]

open Metric

/-- A simple polygonal path meets a small enough ball around its start in its first segment only.

**The radius has to be chosen after the path.** A path may leave a fixed ball around its start and
return to it; simplicity rules out only a return to the start itself. The proof chooses a radius
from the positive distance to the compact tail of the path.

The tail of the path is compact and misses the initial vertex by simplicity, so a positive distance
from the tail supplies a radius for which only the first segment meets the ball. -/
theorem exists_ball_inter_subset_firstSegment {x y : α} {P : PolygonalPath x y} (hP : P.IsSimple)
    (hxy : x ≠ y) : ∃ ρ > 0, P.toSet ∩ closedBall x ρ ⊆ segment ℝ x P.firstTip := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ b _ Q =>
    obtain ⟨hab, -, hinter⟩ := isSimple_cons_iff.mp hP
    have hxQ : x ∉ Q.toSet := fun hx ↦ hab (by simpa using hinter ⟨left_mem_segment .., hx⟩)
    have hKcompact : IsCompact Q.toSet := by
      rw [toSet_eq_insert_biUnion]
      exact isCompact_singleton.union
        (Q.edges.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_segment _ _)
    obtain ⟨δ, hδpos, hδle⟩ := exists_pos_le_dist_of_notMem hKcompact.isClosed hxQ
    refine ⟨δ / 2, half_pos hδpos, fun u ⟨huP, huball⟩ ↦ ?_⟩
    rw [toSet_cons] at huP
    obtain huseg | huQ := huP
    · exact huseg
    linarith [mem_closedBall'.mp huball, hδle u huQ, hδpos]

end Metric

end PolygonalPath
