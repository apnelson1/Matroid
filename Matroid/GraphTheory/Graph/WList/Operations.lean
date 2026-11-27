module

public import Matroid.GraphTheory.Graph.WList.Basic

import Matroid.ForMathlib.List.Basic

/-!
Cutting, removing, and decomposing walk lists.
-/

@[expose] public section

/-! ## Edge removal and loop removal -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w' w₀ w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β}

namespace WList

section edgeRemove

/-- Remove edges from a `WList` that belong to a given edge set `F`. -/
def edgeRemove (F : Set β) [DecidablePred (· ∈ F)] : WList α β → WList α β
  | nil x => nil x
  | cons x e w => if e ∈ F then edgeRemove F w else cons x e (edgeRemove F w)

variable [DecidablePred (· ∈ F)]

@[simp]
lemma edgeRemove_nil : (nil x (β := β)).edgeRemove F = nil x := rfl

@[grind =]
lemma edgeRemove_cons (x : α) (e : β) (w : WList α β) :
    (cons x e w).edgeRemove F = if e ∈ F then edgeRemove F w else cons x e (w.edgeRemove F) :=
  rfl

@[simp]
lemma edgeRemove_cons_of_mem (heF : e ∈ F) (x : α) (w : WList α β) :
    (cons x e w).edgeRemove F = w.edgeRemove F := by
  simp [edgeRemove_cons, heF]

@[simp]
lemma edgeRemove_cons_of_notMem (heF : e ∉ F) (x : α) (w : WList α β) :
    (cons x e w).edgeRemove F = cons x e (w.edgeRemove F) := by
  simp [edgeRemove_cons, heF]

@[simp]
lemma edgeRemove_empty (w : WList α β) : w.edgeRemove (∅ : Set β) = w := by
  induction w with
  | nil => simp
  | cons u e w ih => simp [ih]

lemma edgeRemove_notMem_edge (w : WList α β) (e : β) (he : e ∈ F) : e ∉ (w.edgeRemove F).edge := by
  induction w with
  | nil => simp
  | cons u f w ih =>
    by_cases hf : f ∈ F
    · rwa [edgeRemove_cons_of_mem hf]
    simp only [cons_edge, List.mem_cons, edgeRemove_cons_of_notMem hf]
    rintro (rfl | hmem)
    · exact hf he
    · exact ih hmem

@[simp]
lemma edgeRemove_edgeRemove (F F' : Set β) [DecidablePred (· ∈ F)]
    [DecidablePred (· ∈ F')] [DecidablePred (· ∈ F ∪ F')] (w : WList α β) :
    (w.edgeRemove F).edgeRemove F' = w.edgeRemove (F ∪ F') := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [edgeRemove_cons, Set.mem_union]
    by_cases he : e ∈ F
    · simp [he, ih]
    by_cases he' : e ∈ F'
    · simp [he, he', ih]
    simp [he, he', ih]

@[simp]
lemma edgeRemove_last (w : WList α β) : (w.edgeRemove F).last = w.last := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    rw [edgeRemove_cons]
    split_ifs with he <;> simp [ih]

@[simp]
lemma edgeRemove_edge (w : WList α β) : (w.edgeRemove F).edge = w.edge.filter (· ∉ F) := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    rw [edgeRemove_cons]
    split_ifs with he <;> simp [ih, he]

@[simp]
lemma mem_edgeRemove_edge_iff : e ∈ (w.edgeRemove F).edge ↔ e ∈ w.edge ∧ e ∉ F := by
  rw [edgeRemove_edge]
  simp

@[simp]
lemma edgeRemove_edgeSet (w : WList α β) : E(w.edgeRemove F) = E(w) \ F := by
  ext e
  simp

lemma edgeRemove_append_eq_right (w₁ w₂ : WList α β) (hw₁ : E(w₁) ⊆ F) :
    (w₁ ++ w₂).edgeRemove F = w₂.edgeRemove F := by
  induction w₁ with
  | nil => simp
  | cons u e w ih => grind [cons_edgeSet]

end edgeRemove

section noLoop

/-- A `WList` has no loops if no edge connects a vertex to the next vertex being itself. -/
def NoLoop : WList α β → Prop
  | nil _ => True
  | cons x _ w => x ≠ w.first ∧ w.NoLoop

@[simp]
lemma noLoop_nil (x : α) : (nil x (β := β)).NoLoop := by
  simp [NoLoop]

@[simp]
lemma noLoop_cons (x : α) (e : β) (w : WList α β) :
    (cons x e w).NoLoop ↔ x ≠ w.first ∧ w.NoLoop := by
  simp [NoLoop]

@[simp]
lemma noLoop_of_vertex_nodup (hw : w.vertex.Nodup) : w.NoLoop := by
  induction w with
  | nil => simp
  | cons x e w ih =>
    simp only [cons_vertex, nodup_cons] at hw
    refine ⟨?_, ih hw.2⟩
    rintro rfl
    exact hw.1 w.first_mem

lemma noLoop_iff_ne_of_dInc : w.NoLoop ↔ ∀ e x y, w.DInc e x y → x ≠ y := by
  refine ⟨fun h e x y hex ↦ ?_, fun h ↦ ?_⟩
  · induction hex with simp_all
  induction w with
  | nil u => simp
  | cons u e w ih =>
    simp only [noLoop_cons, ne_eq, h e u w.first (by simp), not_false_eq_true, true_and]
    exact ih fun e x y hex ↦ h e x y (by simp [hex])

lemma noLoop_iff_not_dInc : w.NoLoop ↔ ∀ e x, ¬ w.DInc e x x := by
  rw [noLoop_iff_ne_of_dInc]
  grind

@[simp]
lemma NoLoop.not_dInc (h : w.NoLoop) (e : β) (x : α) : ¬ w.DInc e x x := by
  rw [noLoop_iff_not_dInc] at h
  exact h e x

lemma noLoop_iff_ne_of_isLink : w.NoLoop ↔ ∀ e x y, w.IsLink e x y → x ≠ y := by
  refine ⟨fun h e x y hxy ↦ ?_, fun h ↦ ?_⟩
  · induction hxy with simp_all [eq_comm]
  induction w with
  | nil u => simp
  | cons u e w ih =>
    simp only [noLoop_cons, ne_eq, h e u w.first (DInc.isLink <| by simp), not_false_eq_true,
      true_and]
    exact ih fun e x y hxy ↦ h e x y <| hxy.cons ..

lemma noLoop_iff_not_isLink : w.NoLoop ↔ ∀ e x, ¬ w.IsLink e x x := by
  rw [noLoop_iff_ne_of_isLink]
  grind

@[simp]
lemma NoLoop.not_isLink (h : w.NoLoop) (e : β) (x : α) : ¬ w.IsLink e x x := by
  rw [noLoop_iff_not_isLink] at h
  exact h e x

end noLoop

section deloop

variable [DecidableEq α]

/-- Remove loops from a `WList` by removing edges where the source equals the target. -/
def deloop : WList α β → WList α β
| nil x => nil x
| cons x e w =>
  if x = w.first then deloop w else cons x e (deloop w)

@[simp]
lemma deloop_nil (x : α) : (nil x (β := β)).deloop = nil x := by
  simp [deloop]

@[grind =]
lemma deloop_cons_eq_ite (x : α) (e : β) (w : WList α β) :
    (cons x e w).deloop = if x = w.first then deloop w else cons x e w.deloop := by
  simp [deloop]

@[simp]
lemma deloop_cons_of_eq_first (hxw : x = w.first) (e) :
    (cons x e w).deloop = deloop w := by
  simp [deloop, hxw]

@[simp]
lemma deloop_cons_of_ne_first (hxw : x ≠ w.first) (e) :
    (cons x e w).deloop = cons x e (deloop w) := by
  simp [deloop, hxw]

@[simp]
lemma deloop_first (w : WList α β) : w.deloop.first = w.first := by
  cases w with
  | nil => simp
  | cons u e w =>
    simp only [deloop, apply_ite, first_cons, ite_eq_right_iff]
    intro heq
    rw [deloop_first, heq]

@[simp]
lemma deloop_last (w : WList α β) : w.deloop.last = w.last := by
  cases w with
  | nil => simp
  | cons u e w =>
    simp only [last_cons]
    by_cases heq : u = w.first
    · rw [deloop_cons_of_eq_first heq, deloop_last]
    rw [deloop_cons_of_ne_first heq, last_cons, deloop_last]

lemma deloop_isSublist (w : WList α β) : w.deloop.IsSublist w := by
  cases w with
  | nil => simp
  | cons u e w =>
    by_cases heq : u = w.first
    · rw [deloop_cons_of_eq_first heq]
      exact w.deloop_isSublist.trans (by simp)
    rw [deloop_cons_of_ne_first heq]
    exact (deloop_isSublist w).cons₂ _ _ (by simp)

@[simp]
lemma deloop_vertexSet (w : WList α β) : V(w.deloop) = V(w) := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [deloop_cons_eq_ite, apply_ite, cons_vertexSet]
    split_ifs with hu
    · subst u
      simpa
    simp [ih]

@[simp]
lemma mem_deloop_iff : x ∈ w.deloop ↔ x ∈ w := by
  rw [← mem_vertexSet_iff, deloop_vertexSet, mem_vertexSet_iff]

@[gcongr]
lemma deloop_isSublist_mono (h : w₁.IsSublist w₂) : w₁.deloop.IsSublist w₂.deloop := by
  induction h with
  | nil h => simpa
  | cons x e h ih =>
    rw [deloop_cons_eq_ite]
    split_ifs with hx
    · subst x
      exact ih
    exact ih.cons x e
  | cons₂ x e h h_eq ih =>
    rename_i w₁ w₂
    simp_rw [deloop_cons_eq_ite]
    obtain rfl | hx := eq_or_ne x w₁.first
    · simpa [h_eq]
    simp only [hx, ↓reduceIte, h_eq ▸ hx]
    apply ih.cons₂ ..
    simpa

lemma deloop_noLoop (w : WList α β) : w.deloop.NoLoop := by
  cases w with
  | nil => simp
  | cons u e w =>
    by_cases heq : u = w.first
    · rw [deloop_cons_of_eq_first heq]
      apply deloop_noLoop
    simp only [deloop_cons_of_ne_first heq, noLoop_cons, deloop_first, ne_eq]
    exact ⟨heq, w.deloop_noLoop⟩

@[simp]
lemma deloop_eq_self (hw : w.NoLoop) : w.deloop = w := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [noLoop_cons] at hw
    rw [deloop_cons_of_ne_first hw.1, ih hw.2]

@[simp]
lemma deloop_eq_self_iff : w.deloop = w ↔ w.NoLoop :=
  ⟨fun h ↦ by rw [← h]; exact deloop_noLoop w, deloop_eq_self⟩

end deloop

end WList

end

/-! ## Cutting operations -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w' w₀ w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β}

namespace WList

/-! # Cutting wLists Off -/

section pred

variable {P : α → Prop} [DecidablePred P]

/-- Take the prefix ending at the first vertex satisfying a predicate `P`
(or the entire wList if nothing satisfies `P`). -/
def prefixUntil (w : WList α β) (P : α → Prop) [DecidablePred P] : WList α β :=
  match w with
  | nil x => nil x
  | cons x e w => if P x then nil x else cons x e (prefixUntil w P)

@[simp] lemma prefixUntil_nil : (nil u (β := β)).prefixUntil P = nil u := rfl

@[simp, grind =]
lemma prefixUntil_cons (w) :
    (cons x e w).prefixUntil P = if P x then nil x else cons x e (w.prefixUntil P) := rfl

/-- The prefix of `w` ending at a vertex `x`. Equal to `w` if `x ∉ w`. -/
def prefixUntilVertex [DecidableEq α] (w : WList α β) (x : α) : WList α β := w.prefixUntil (· = x)

@[simp]
lemma prefixUntilVertex_nil [DecidableEq α] : (nil (β := β) u).prefixUntilVertex x = nil u := by
  simp [prefixUntilVertex]

@[simp]
lemma prefixUntilVertex_cons_eq_nil [DecidableEq α] (u e) (w : WList α β) :
    (cons u e w).prefixUntilVertex u = nil u := by
  simp [prefixUntilVertex, prefixUntil_cons]

lemma prefixUntilVertex_cons [DecidableEq α] (u e) (w : WList α β) :
    (cons u e w).prefixUntilVertex x = if u = x then nil u else
    cons u e (w.prefixUntilVertex x) := by
  simp [prefixUntilVertex, prefixUntil]

/-- Take the suffix starting at the first vertex satisfying a predicate `P`,
(or the `Nil` wList on the last vertex if nothing satisfies `P`) -/
def suffixFrom (w : WList α β) (P : α → Prop) [DecidablePred P] : WList α β :=
  match w with
  | nil x => nil x
  | cons x e w => if P x then cons x e w else suffixFrom w P

@[simp] lemma suffixFrom_nil : (nil u (β := β)).suffixFrom P = nil u := rfl

@[simp, grind =]
lemma suffixFrom_cons (w) :
    (cons x e w).suffixFrom P = if P x then cons x e w else w.suffixFrom P := rfl

lemma suffixFrom_isSuffix (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.suffixFrom P).IsSuffix w := by
  induction w with
  | nil u => simp
  | cons u e W ih =>
    simp only [suffixFrom_cons]
    split_ifs
    · simp
    exact ih.trans (by simp)

/-- The suffix of `w` starting at the first occurence of a vertex `x`.
Equal to `[w.last]` if `x ∉ w`. -/
def suffixFromVertex [DecidableEq α] (w : WList α β) (x : α) : WList α β := w.suffixFrom (· = x)

@[simp]
lemma suffixFromVertex_nil [DecidableEq α] : (nil (β := β) u).suffixFromVertex x = nil u := by
  simp [suffixFromVertex]

lemma suffixFromVertex_isSuffix [DecidableEq α] (w : WList α β) (x : α) :
    (w.suffixFromVertex x).IsSuffix w := suffixFrom_isSuffix ..

variable {Q : β → Prop} [DecidablePred Q]

/-- Take the prefix ending at the tail of the first edge satisfying `Q`.
Equal to `w` if no edge satisfies `Q`. -/
def prefixUntilEdge (w : WList α β) (Q : β → Prop) [DecidablePred Q] : WList α β :=
  match w with
  | nil x => nil x
  | cons x e w => if Q e then nil x else cons x e (prefixUntilEdge w Q)

@[simp] lemma prefixUntilEdge_nil : (nil u (β := β)).prefixUntilEdge Q = nil u := rfl

@[grind =]
lemma prefixUntilEdge_cons (w) :
    (cons x e w).prefixUntilEdge Q = if Q e then nil x else cons x e (w.prefixUntilEdge Q) :=
  rfl

@[simp]
lemma prefixUntilEdge_cons_true (he : Q e) : (cons x e w).prefixUntilEdge Q = nil x := by
  grind

@[simp]
lemma prefixUntilEdge_cons_false (he : ¬ Q e) :
    (cons x e w).prefixUntilEdge Q = cons x e (w.prefixUntilEdge Q) := by
  grind

lemma prefixUntilEdge_isPrefix (w : WList α β) (Q : β → Prop) [DecidablePred Q] :
    (w.prefixUntilEdge Q).IsPrefix w := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    simp only [prefixUntilEdge_cons]
    split_ifs
    · simp
    exact ih.cons ..

lemma prefixUntilEdge_length_lt (hQ : ∃ e ∈ E(w), Q e) :
    (w.prefixUntilEdge Q).length < w.length := by
  induction w with
  | nil u => simp at hQ
  | cons u e w ih =>
    simp only [cons_edgeSet, Set.mem_insert_iff, mem_edgeSet_iff, exists_eq_or_imp] at hQ
    grind

/-- Take the suffix starting at the head of the first edge satisfying `Q`.
Equal to `nil w.last` if no edge satisfies `Q`. -/
def suffixFromEdge (w : WList α β) (Q : β → Prop) [DecidablePred Q] : WList α β :=
  match w with
  | nil x => nil x
  | cons _ e w => if Q e then w else suffixFromEdge w Q

@[simp] lemma suffixFromEdge_nil : (nil u (β := β)).suffixFromEdge Q = nil u := rfl

@[grind =]
lemma suffixFromEdge_cons (w) :
    (cons x e w).suffixFromEdge Q = if Q e then w else w.suffixFromEdge Q := rfl

@[simp]
lemma suffixFromEdge_cons_true (he : Q e) : (cons x e w).suffixFromEdge Q = w := by
  grind [suffixFromEdge]

@[simp]
lemma suffixFromEdge_cons_false (he : ¬ Q e) :
    (cons x e w).suffixFromEdge Q = (w.suffixFromEdge Q) := by
  grind

lemma suffixFromEdge_isSuffix (w : WList α β) (Q : β → Prop) [DecidablePred Q] :
    (w.suffixFromEdge Q).IsSuffix w := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    simp only [suffixFromEdge_cons]
    split_ifs
    · simp
    exact ih.trans (by simp)

lemma suffixFromEdge_length_lt (hQ : ∃ e ∈ E(w), Q e) : (w.suffixFromEdge Q).length < w.length := by
  induction w with
  | nil u => simp at hQ
  | cons u e w ih =>
    simp only [cons_edgeSet, Set.mem_insert_iff, mem_edgeSet_iff, exists_eq_or_imp] at hQ
    grind

/-- The prefix of `w` ending just before the first occurrence of edge `e`.
Equal to `w` if `e ∉ w.edge`. -/
def prefixUntilEdgeLabel [DecidableEq β] (w : WList α β) (e : β) : WList α β :=
  w.prefixUntilEdge (· = e)

/-- The suffix of `w` starting just after the first occurrence of edge `e`.
Equal to `nil w.last` if `e ∉ w.edge`. -/
def suffixFromEdgeLabel [DecidableEq β] (w : WList α β) (e : β) : WList α β :=
  w.suffixFromEdge (· = e)

/-- Take the prefix of `w` ending at the last occurence of `x` in `w`.
Equal to `w` if `x ∉ w`. -/
def prefixUntilLast (w : WList α β) (P : α → Prop) [DecidablePred P] : WList α β :=
  (w.reverse.suffixFrom P).reverse

/-- Take the suffix of `w` starting at the last occurence of `P` in `w`.
If `P` never occurs, this is all of `w`. -/
def suffixFromLast (w : WList α β) (P : α → Prop) [DecidablePred P] : WList α β :=
  (w.reverse.prefixUntil P).reverse

end pred

section index

/-- Remove the first vertex and edge from a wList -/
def tail : WList α β → WList α β
  | nil x => nil x
  | cons _ _ w => w

@[simp, grind =]
lemma tail_nil (x : α) : (nil x (β := β)).tail = nil x := rfl

@[simp, grind =]
lemma tail_cons (x e) (w : WList α β) : (cons x e w).tail = w := rfl

lemma edgeMap_tail {β' : Type*} (w : WList α β) (σ : β → β') :
    (w.edgeMap σ).tail = w.tail.edgeMap σ := by
  induction w with simp

lemma map_tail {α' : Type*} (w : WList α β) (f : α → α') :
    (w.map f).tail = w.tail.map f := by
  induction w with simp

/-- Remove the last edge and vertex from a wList. This is the reverse of the reversed tail. -/
def dropLast : WList α β → WList α β
| nil x => nil x
| cons x _ (nil _) => nil x
| cons x e (cons y e' w) => cons x e ((cons y e' w).dropLast)

@[simp]
lemma dropLast_nil : (nil x : WList α β).dropLast = nil x := rfl

@[simp]
lemma dropLast_cons_nil : (cons x e (nil y) : WList α β).dropLast = nil x := rfl

@[simp]
lemma dropLast_cons_cons :
  (cons x e (cons y e' w) : WList α β).dropLast = cons x e ((cons y e' w).dropLast) := rfl

variable {n m : ℕ}

/-- Take the first `n` vertices from a `WList`. Returns the entire list if `n ≥ w.length + 1`. -/
def take : WList α β → ℕ → WList α β
  | nil x, _ => nil x
  | cons x _ _, 0 => nil x
  | cons x e w, n+1 => cons x e (w.take n)

@[simp]
lemma take_nil (x : α) (n : ℕ) : (nil x (β := β)).take n = nil x := rfl

@[simp]
lemma take_zero (w : WList α β) : w.take 0 = nil w.first := by
  cases w with simp [take]

@[simp]
lemma take_cons_succ (x e) (w : WList α β) (n : ℕ) :
  (cons x e w).take (n+1) = cons x e (w.take n) := rfl

/-- Drop the first `n` vertices from a `WList`. Returns `nil w.last` if `n ≥ w.length + 1`. -/
def drop : WList α β → ℕ → WList α β
  | w, 0 => w
  | nil x, _ => nil x
  | cons _ _ w, n+1 => w.drop n

@[simp]
lemma drop_zero (w : WList α β) : w.drop 0 = w := by
  match w with
  | .nil u => rfl
  | .cons u e w => rfl

@[simp]
lemma drop_nil (x : α) (n : ℕ) : (nil x (β := β)).drop n = nil x := by
  match n with
  | 0 => rfl
  | n + 1 => rfl

@[simp]
lemma drop_cons_succ (x e) (w : WList α β) (n : ℕ) :
  (cons x e w).drop (n+1) = w.drop n := rfl

end index

section dedup

variable [DecidableEq α]

/-- Remove duplicate vertices from a `WList` to give a duplicate-free sublist. -/
def dedup : WList α β → WList α β
  | nil x => nil x
  | cons x e w =>
    have := (w.suffixFromVertex_isSuffix x).length_le
    if x ∈ w then dedup (w.suffixFromVertex x) else cons x e (dedup w)
  termination_by w => w.length

@[simp]
lemma dedup_nil (x : α) : (nil x (β := β)).dedup = nil x := by
  simp [dedup]

end dedup

end WList

end

/-! ## Cutting at indices -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w' w₀ w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β}

namespace WList

variable {P : α → Prop} [DecidablePred P] {n m : ℕ}

/-- The vertices of a wList other than its first and last vertices. -/
def internalVertexSet (w : WList α β) : Set α :=
  {x | x ∈ w.vertex.tail.dropLast}

@[simp]
lemma tail_last (w : WList α β) : w.tail.last = w.last := by
  induction w with simp

lemma tail_edge (w : WList α β) : w.tail.edge = w.edge.tail := by
  induction w with simp

@[simp, grind =]
lemma tail_length (w : WList α β) : w.tail.length = w.length - 1 := by
  induction w with simp

lemma Nonempty.length_eq_tail_vertex_length (hw : w.Nonempty) :
    w.length = w.tail.vertex.length := by
  induction w with simp_all

lemma mem_tail_iff_of_nodup (hw : Nodup w.vertex) (hne : w.Nonempty) :
    x ∈ w.tail ↔ x ∈ w ∧ x ≠ w.first := by
  induction w with aesop

lemma first_notMem_tail_of_nodup (hw : Nodup w.vertex) (hne : w.Nonempty) :
    w.first ∉ w.tail := by
  simp [mem_tail_iff_of_nodup hw hne]

lemma tail_vertexSet_of_nodup (hw : Nodup w.vertex) (hne : w.Nonempty) :
    V(w.tail) = V(w) \ {w.first} := by
  simp_rw [WList.vertexSet, mem_tail_iff_of_nodup hw hne]
  aesop

lemma Nonempty.cons_tail (hw : w.Nonempty) : w.tail.cons w.first (hw.firstEdge w) = w := by
  cases hw with simp

@[simp]
lemma Nonempty.vertex_tail (hw : w.Nonempty) : w.tail.vertex = w.vertex.tail := by
  induction w with simp_all

@[simp]
lemma tail_isSuffix (w : WList α β) : w.tail.IsSuffix w := by
  induction w with simp

@[simp]
lemma eq_first_or_mem_tail (h : x ∈ w) : x = w.first ∨ x ∈ w.tail := by
  induction w with simp_all

lemma mem_iff_eq_first_or_mem_tail : x ∈ w ↔ x = w.first ∨ x ∈ w.tail := by
  refine ⟨eq_first_or_mem_tail, ?_⟩
  rintro (rfl | hx)
  · simp
  exact w.tail_isSuffix.mem hx

lemma mem_iff_eq_vertex_first_or_mem_tail : x ∈ w ↔ x = w.first ∨ x ∈ w.vertex.tail := by
  refine ⟨by induction w with simp_all, ?_⟩
  rintro (rfl | hx)
  · simp
  exact mem_of_mem_tail hx

/-- A vertex of a wList is either its first vertex, an internal vertex, or its last vertex. -/
lemma mem_iff_eq_first_or_mem_internalVertexSet_or_eq_last :
    x ∈ w ↔ x = w.first ∨ x ∈ w.internalVertexSet ∨ x = w.last := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain rfl | hx := mem_iff_eq_vertex_first_or_mem_tail.mp hx
    · exact Or.inl rfl
    have hne : w.vertex.tail ≠ [] := List.ne_nil_of_mem hx
    obtain hx | rfl := (List.mem_iff_mem_dropLast_or_eq_getLast hne).mp hx
    · exact .inr <| .inl hx
    exact .inr <| .inr <| by rw [← vertex_getLast, ← List.getLast_tail hne]
  rintro (rfl | hx | rfl)
  · simp
  · exact mem_of_mem_tail (List.mem_of_mem_dropLast hx)
  · simp

/-- The internal vertices of `cons x e w` are the vertices of `w` other than its last one.
This subsumes the `nil`/`cons` case split on the tail: `w.vertex.dropLast` is already empty when
`w` is trivial. -/
lemma internalVertexSet_cons (x : α) (e : β) (w : WList α β) :
    (cons x e w).internalVertexSet = {z | z ∈ w.vertex.dropLast} := rfl

lemma mem_internalVertexSet_cons {x : α} {e : β} {w : WList α β} :
    z ∈ (cons x e w).internalVertexSet ↔ z ∈ w.vertex.dropLast := Iff.rfl

lemma internalVertexSet_cons_nil (x : α) (e : β) (y : α) :
    (cons x e (nil y)).internalVertexSet = ∅ := by
  simp [internalVertexSet]

lemma internalVertexSet_cons_cons (x : α) (e : β) (y : α) (f : β) (w : WList α β) :
    (cons x e (cons y f w)).internalVertexSet =
      insert y (cons y f w).internalVertexSet := by
  simp [internalVertexSet, cons_vertex_dropLast]
  ext z
  simp [mem_insert_iff]

lemma internalVertexSet_reverse (w : WList α β) :
    w.reverse.internalVertexSet = w.internalVertexSet := by
  simp only [internalVertexSet, reverse_vertex]
  ext x
  cases w with
  | nil => simp
  | cons a e w =>
    cases w with
    | nil => simp
    | cons b f w => simp [List.mem_reverse, or_comm]

lemma internalVertexSet_append_of_nonempty {w₁ w₂ : WList α β}
    (h₁ : w₁.Nonempty) (h₂ : w₂.Nonempty) :
    (w₁ ++ w₂).internalVertexSet = w₁.internalVertexSet ∪ insert w₂.first w₂.internalVertexSet := by
  induction w₁ with
  | nil x => simp at h₁
  | cons x e w ih =>
    cases w with
    | nil y =>
      cases w₂ with
      | nil z => simp at h₂
      | cons z f w =>
        ext z
        simp [internalVertexSet, cons_vertex_dropLast]
    | cons y f w =>
      simp only [cons_append, internalVertexSet_cons_cons]
      rw [← cons_append, ih (by simp)]
      ext z
      simp only [mem_insert_iff, mem_union]
      tauto

/-- An internal vertex is a vertex. -/
lemma mem_of_mem_internalVertexSet (hx : x ∈ w.internalVertexSet) : x ∈ w :=
  mem_iff_eq_first_or_mem_internalVertexSet_or_eq_last.mpr (Or.inr (Or.inl hx))

/-- A vertex that is neither end is internal.  No `Nodup` hypothesis is needed in this
direction; see `mem_internalVertexSet_iff_of_nodup` for the converse. -/
lemma mem_internalVertexSet_of_mem_ne_ends {W : WList α β} {x : α} (hx : x ∈ W)
    (hne : x ≠ W.first ∧ x ≠ W.last) : x ∈ W.internalVertexSet := by
  obtain rfl | hx_tail := (mem_iff_eq_vertex_first_or_mem_tail).mp hx
  · exact (hne.1 rfl).elim
  have htail_ne : W.vertex.tail ≠ [] := List.ne_nil_of_mem hx_tail
  obtain hx_dl | rfl := (List.mem_iff_mem_dropLast_or_eq_getLast htail_ne).mp hx_tail
  · exact hx_dl
  exact (hne.2 (by rw [← vertex_getLast, ← List.getLast_tail htail_ne])).elim

/-- An internal vertex of `w` is `w.get m` for some `0 < m < w.length`. -/
lemma exists_get_of_mem_internalVertexSet (hx : x ∈ w.internalVertexSet) :
    ∃ m, 0 < m ∧ m < w.length ∧ w.get m = x := by
  simp only [internalVertexSet, Set.mem_ofPred_eq] at hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_dropLast, List.length_tail, length_vertex] at hk
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [get_eq_getElem_vertex _ (by omega), List.getElem_dropLast, List.getElem_tail]

/-- The internal vertices of a sublist belong to the ambient wList. -/
lemma IsSublist.internalVertexSet_subset (h : w₀.IsSublist w) : w₀.internalVertexSet ⊆ V(w) :=
  fun _ hx ↦ h.mem <| mem_of_mem_tail <| List.mem_of_mem_dropLast hx

/-- Internal vertices of a sublist are internal vertices of the original list. -/
lemma IsSublist.internalVertexSet_subset_internalVertexSet {w w' : WList α β}
    (h : w'.IsSublist w) : w'.internalVertexSet ⊆ w.internalVertexSet := by
  have hsub : List.Sublist w'.vertex.tail.dropLast w.vertex.tail.dropLast := by
    simpa only [List.tail_reverse, List.reverse_reverse] using
      h.sublist.tail.reverse.tail.reverse
  exact hsub.subset

lemma IsSublist.le_tail_of_ne_first {w₀} (h : w₀ ≤ w) (hne : w₀.first ≠ w.first) : w₀ ≤ w.tail := by
  induction h with
  | nil h =>
    obtain rfl | hx := mem_iff_eq_first_or_mem_tail.mp h
    · exact (hne rfl).elim
    · exact IsSublist.nil hx
  | cons x e h ih => exact h
  | cons₂ x e h h_eq ih => simp at hne

lemma Nonempty.tail_concat (hw : w.Nonempty) (e : β) (x : α) :
    (w.concat e x).tail = w.tail.concat e x := by
  induction w with simp_all

lemma tail_append (hw₁ : w₁.Nonempty) (w₂ : WList α β) : (w₁ ++ w₂).tail = w₁.tail ++ w₂ := by
  induction w₁ with simp_all

lemma Nonempty.tail_isLink_iff (hw : w.Nonempty) (hnd : w.edge.Nodup) :
    w.tail.IsLink f x y ↔ w.IsLink f x y ∧ ¬f = hw.firstEdge := by
  cases hw with | cons u e w =>
  simp only [tail_cons, Nonempty.firstEdge_cons]
  have ⟨hew, hnd⟩ : e ∉ w.edge ∧ w.edge.Nodup := by simpa using hnd
  exact ⟨fun h ↦ ⟨h.cons .., fun hfe ↦ hew <| by simpa [hfe.symm] using h.edge_mem⟩,
    fun ⟨h, hne⟩ ↦ by cases h with simp_all⟩

lemma IsSuffix.eq_or_isSuffix_of_cons {w₁ w₂ : WList α β} (hsf : w₁.IsSuffix w₂) :
    w₁ = w₂ ∨ w₂.Nonempty ∧ w₁.IsSuffix w₂.tail := by
  match hsf with
  | .nil w => exact w.nil_or_nonempty.imp (Nil.eq_nil_last · |>.symm) (by simp)
  | .concat e x w₁ w₂ h =>
    obtain rfl | hne := eq_or_ne w₁ w₂
    · simp
    obtain h := h.eq_or_isSuffix_of_cons.resolve_left hne
    obtain ⟨v, rfl⟩ | hnem := w₂.exists_eq_nil_or_nonempty
    · simp [hne] at h
    rw [hnem.tail_concat]
    exact Or.inr <| ⟨by simp, h.2.concat ..⟩

@[simp]
lemma tail_eq_self_iff (w : WList α β) : w.tail = w ↔ w.Nil := by
  match w with
  | .nil u => simp
  | .cons u e (nil v) => simp
  | .cons u e (cons v f w) =>
    simp only [tail_cons, cons.injEq, not_nil_cons, iff_false, not_and]
    rintro rfl rfl h
    simpa using congr_arg WList.length h

lemma IsSuffix.recOfTail {P : WList α β → Prop} (h : ∀ w, P w → P w.tail) {w₁ w₂}
    (hw₂ : P w₂) (hsf : w₁.IsSuffix w₂) : P w₁ := by
  obtain rfl | ⟨hne, hsf⟩ := hsf.eq_or_isSuffix_of_cons
  · exact hw₂
  have := hne.length_pos
  have : w₂.tail.length < w₂.length := by
    rw [tail_length]
    omega
  exact hsf.recOfTail h (h w₂ hw₂)

lemma idxOf_tail [DecidableEq α] (hw : w.Nonempty) (hxf : w.first ≠ x) (hx : x ∈ w) :
    (w.tail).idxOf x + 1 = w.idxOf x := by
  fun_induction WList.idxOf with simp_all



lemma Nonempty.dropLast_cons (hw : w.Nonempty) (x : α) (e : β) :
    (WList.cons x e w).dropLast = WList.cons x e w.dropLast := by
  cases hw with simp

@[simp]
lemma reverse_tail (w : WList α β) : w.reverse.tail = w.dropLast.reverse := by
  induction w with
  | nil => simp
  | cons u e w ih => cases w with
    | nil => simp
    | cons x f w =>
      rw [reverse_cons, Nonempty.tail_concat, ih, ← reverse_cons, dropLast_cons_cons]
      simp

@[simp] lemma reverse_dropLast (w : WList α β) : w.reverse.dropLast = w.tail.reverse := by
  simpa using (congr_arg reverse w.reverse.reverse_tail).symm

lemma reverse_dropLast_reverse (w : WList α β) : w.reverse.dropLast.reverse = w.tail := by
  simp

lemma reverse_tail_reverse (w : WList α β) : w.reverse.tail.reverse = w.dropLast := by
  simp

@[simp]
lemma dropLast_concat (w : WList α β) (e x) : (w.concat e x).dropLast = w := by
  rw [← reverse_tail_reverse, concat_reverse, tail_cons, reverse_reverse]

lemma Nonempty.concat_dropLast (hw : w.Nonempty) : w.dropLast.concat hw.lastEdge w.last = w := by
  simpa [hw.firstEdge_reverse] using congr_arg WList.reverse hw.reverse.cons_tail

lemma Nonempty.exists_concat (hw : w.Nonempty) :
    ∃ (w' : WList α β) (e : β) (x : α), w'.concat e x = w :=
  ⟨w.dropLast, hw.lastEdge, w.last, hw.concat_dropLast⟩

lemma Nontrivial.exists_cons_concat (hw : w.Nontrivial) :
    ∃ x e w' f y, w = cons x e (concat w' f y) := by
  obtain ⟨x, e, w1, rfl⟩ := hw.nonempty.exists_cons
  rw [cons_nontrivial_iff] at hw
  obtain ⟨w', f, y, rfl⟩ := hw.exists_concat
  use x, e, w', f, y

@[simp]
lemma dropLast_first (w : WList α β) : (w.dropLast).first = w.first := by
  rw [← reverse_last, ← reverse_tail, tail_last, reverse_last]

@[simp]
lemma dropLast_cons_concat : (cons x e (concat w e' y)).dropLast = cons x e w := by
  rw [← cons_concat, dropLast_concat]

@[simp]
lemma Nonempty.vertex_dropLast (h : w.Nonempty) : w.dropLast.vertex = w.vertex.dropLast := by
  rw [← reverse_tail_reverse, reverse_vertex, Nonempty.vertex_tail (by simpa)]
  simp

@[simp]
lemma dropLast_edge (w : WList α β) : (w.dropLast).edge = w.edge.dropLast := by
  rw [← reverse_tail_reverse, reverse_edge, tail_edge, reverse_edge, ← dropLast_reverse,
    List.reverse_reverse]

@[simp, grind =]
lemma dropLast_length (w : WList α β) : w.dropLast.length = w.length - 1 := by
  induction w with | nil => simp | cons u e w ih => cases w with simp_all

lemma append_dropLast (w₁ : WList α β) (hw₂ : w₂.Nonempty) :
    (w₁ ++ w₂).dropLast = w₁ ++ w₂.dropLast := by
  induction w₁ with
  | nil u => simp
  | cons u e w ih => rw [cons_append, cons_append, Nonempty.dropLast_cons (by simp [hw₂]), ih]

lemma mem_iff_eq_mem_dropLast_or_eq_last : u ∈ w ↔ u ∈ w.dropLast ∨ u = w.last := by
  rw [← mem_reverse, mem_iff_eq_first_or_mem_tail, or_comm, reverse_tail, mem_reverse,
    reverse_first]

lemma mem_iff_eq_mem_vertex_dropLast_or_eq_last : u ∈ w ↔ u ∈ w.vertex.dropLast ∨ u = w.last := by
  rw [← mem_reverse, mem_iff_eq_vertex_first_or_mem_tail, or_comm, reverse_vertex, tail_reverse,
    List.mem_reverse, reverse_first]

lemma eq_last_or_mem_dropLast (h : x ∈ w) : x = w.last ∨ x ∈ w.dropLast := by
  grind [mem_iff_eq_mem_dropLast_or_eq_last]

lemma IsSublist.le_dropLast_of_ne_last (h : w₀ ≤ w) (hne : w₀.last ≠ w.last) : w₀ ≤ w.dropLast := by
  induction h with
  | nil hx =>
    obtain hx | hx := mem_iff_eq_mem_dropLast_or_eq_last.mp hx
    · exact IsSublist.nil hx
    · exact (hne hx).elim
  | @cons x e w₁ w₂ h ih =>
    have hl : w₁.last ≠ w₂.last := by simpa [last_cons] using hne
    cases w₂ with
    | nil y =>
      obtain rfl := isSublist_nil_iff.mp h
      simp at hne
    | cons y f w₂' =>
      rw [Nonempty.dropLast_cons (by simp)]
      exact le_trans (ih hl) (isSublist_cons_self ..)
  | @cons₂ x e w₁ w₂ h h_eq ih =>
    have hl : w₁.last ≠ w₂.last := by simpa [last_cons] using hne
    cases w₂ with
    | nil y =>
      obtain rfl := isSublist_nil_iff.mp h
      simp at hne
    | cons y f w₂' =>
      rw [Nonempty.dropLast_cons (by simp)]
      exact IsSublist.cons₂ x e (ih hl) (by simpa [dropLast_first] using h_eq)

lemma dropLast_vertexSet_of_nodup (hw : w.vertex.Nodup) (hne : w.Nonempty) :
    V(w.dropLast) = V(w) \ {w.last} := by
  rw [← reverse_vertexSet, ← reverse_tail, tail_vertexSet_of_nodup (by simpa) (by simpa)]
  simp

lemma mem_dropLast_iff_of_nodup (hw : w.vertex.Nodup) (hne : w.Nonempty) :
    x ∈ w.dropLast ↔ x ∈ w ∧ x ≠ w.last := by
  rw [← reverse_tail_reverse, mem_reverse, mem_tail_iff_of_nodup (by simpa) (by simpa),
    mem_reverse, reverse_first]

/-- Membership in the vertex list with the last vertex removed.  Unlike
`mem_dropLast_iff_of_nodup` this needs no `Nonempty` hypothesis: both sides are false when `w`
is trivial. -/
lemma mem_vertex_dropLast_iff_of_nodup (hw : w.vertex.Nodup) :
    x ∈ w.vertex.dropLast ↔ x ∈ w ∧ x ≠ w.last := by
  obtain hnil | hne := w.nil_or_nonempty
  · obtain ⟨y, rfl⟩ := hnil.exists_eq_nil
    simp
  · rw [← hne.vertex_dropLast]
    exact mem_dropLast_iff_of_nodup hw hne

/-- On a walk without repeated vertices, the internal vertices are exactly the vertices that are
neither end. -/
lemma mem_internalVertexSet_iff_of_nodup (hw : w.vertex.Nodup) :
    x ∈ w.internalVertexSet ↔ x ∈ w ∧ x ≠ w.first ∧ x ≠ w.last := by
  refine ⟨fun hx ↦ ?_,
    fun ⟨hx, h1, h2⟩ ↦ mem_internalVertexSet_of_mem_ne_ends hx ⟨h1, h2⟩⟩
  cases w with
  | nil y => simp [internalVertexSet] at hx
  | cons u e w =>
    rw [cons_vertex, List.nodup_cons] at hw
    rw [mem_internalVertexSet_cons, mem_vertex_dropLast_iff_of_nodup hw.2] at hx
    refine ⟨by simp [hx.1], fun h ↦ hw.1 ?_, by simpa using hx.2⟩
    subst h
    exact hx.1

lemma first_notMem_internalVertexSet_of_nodup (hw : w.vertex.Nodup) :
    w.first ∉ w.internalVertexSet :=
  fun h ↦ ((mem_internalVertexSet_iff_of_nodup hw).1 h).2.1 rfl

lemma last_notMem_internalVertexSet_of_nodup (hw : w.vertex.Nodup) :
    w.last ∉ w.internalVertexSet :=
  fun h ↦ ((mem_internalVertexSet_iff_of_nodup hw).1 h).2.2 rfl

lemma dropLast_isPrefix (w : WList α β) : w.dropLast.IsPrefix w := by
  rw [← reverse_isSuffix_reverse_iff, ← reverse_tail]
  apply tail_isSuffix

lemma dropLast_isPrefix_append_right (hw₁ : w₁.Nonempty) : w₁.dropLast.IsPrefix (w₁ ++ w₂) := by
  obtain ⟨w', e, x, rfl⟩ := hw₁.exists_concat
  simp only [dropLast_concat, WList.concat_append]
  exact w'.isPrefix_append_right (by simp)

protected lemma tail_dropLast (hw : w.length ≠ 1) : w.tail.dropLast = w.dropLast.tail := by
  induction w with | nil => simp | cons u e w ih => cases w with simp_all

lemma Nontrivial.tail_dropLast (hw : w.Nontrivial) : w.tail.dropLast = w.dropLast.tail :=
  WList.tail_dropLast hw.one_lt_length.ne.symm

@[simp]
lemma tail_nil_iff : w.tail.Nil ↔ w.length ≤ 1 := by
  cases w with simp

@[simp]
lemma tail_nonempty_iff : w.tail.Nonempty ↔ w.Nontrivial := by
  cases w with simp
alias ⟨_, Nontrivial.tail_nonempty⟩ := tail_nonempty_iff

@[simp]
lemma zip_tail (a : List α) {b : List β} (hb : b ≠ []) (h) :
    (WList.zip a b h).tail = WList.zip a.tail b.tail (by
      rw [length_tail_add_one _ (by simpa [List.length_pos_iff]),
        length_tail, ← h, Nat.add_sub_cancel]) := by
  match a, b with
  | [], _ => simp at h
  | _, [] => simp at hb
  | x :: a, e :: b => simp

@[simp]
lemma zip_dropLast (a : List α) {b : List β} (hb : b ≠ []) (h) :
    (WList.zip a b h).dropLast = WList.zip a.dropLast b.dropLast (by
      rw [length_dropLast, Nat.sub_add_cancel, length_dropLast, ← h, Nat.add_sub_cancel]
      simpa [one_le_iff_ne_zero]) := by
  rw! [← reverse_inj_iff, zip_reverse, ← tail_reverse, ← tail_reverse, ← zip_tail _ (by simpa)
    (by simpa), ← reverse_tail, zip_reverse]
  rfl

lemma idxOf_dropLast [DecidableEq α] (hw : w.Nonempty) (hx : x ∈ w) :
    (w.dropLast).idxOf x = w.idxOf x := by
  induction w using concat_induction with simp_all | concat w e u IH =>
  obtain h_mem | h_notMem := em (x ∈ w)
  · exact (idxOf_concat_of_mem h_mem).symm
  replace hx : x = u := by tauto
  fun_induction w.idxOf x with simp_all

@[simp]
lemma dropLast_nonempty_iff : w.dropLast.Nonempty ↔ w.Nontrivial := by
  rw [← reverse_tail_reverse, reverse_nonempty, tail_nonempty_iff, reverse_nontrivial_iff]

alias ⟨_, Nontrivial.dropLast_nonempty⟩ := dropLast_nonempty_iff

@[simp]
lemma dropLast_eq_self_iff (w : WList α β) : w.dropLast = w ↔ w.Nil := by
  match w with
  | .nil u => simp
  | .cons u e (nil v) => simp
  | .cons u e (cons v f w) =>
    simpa [not_nil_cons, iff_false, ne_eq] using (cons v f w).dropLast_eq_self_iff

lemma Nontrivial.dropLast_firstEdge (hw : w.Nontrivial) :
    hw.dropLast_nonempty.firstEdge = hw.nonempty.firstEdge := by
  cases hw with simp

lemma Nonempty.firstEdge_notMem_tail (hw : w.Nonempty) (hnd : w.edge.Nodup) :
    hw.firstEdge w ∉ w.tail.edge := by
  cases hw with simp_all

lemma Nonempty.lastEdge_notMem_dropLast (hw : w.Nonempty) (hnd : w.edge.Nodup) :
    hw.lastEdge w ∉ w.dropLast.edge := by
  have := hw.reverse.firstEdge_notMem_tail <| by simpa
  rw [hw.firstEdge_reverse] at this
  simp_all

lemma Nontrivial.tail_lastEdge (hw : w.Nontrivial) :
    hw.tail_nonempty.lastEdge = hw.nonempty.lastEdge := by
  convert hw.reverse.dropLast_firstEdge using 1
  · simp [hw.tail_nonempty.firstEdge_reverse]
  rfl

lemma Nontrivial.firstEdge_ne_lastEdge (hw : w.Nontrivial) (hnd : w.edge.Nodup) :
    hw.nonempty.firstEdge ≠ hw.nonempty.lastEdge := by
  refine fun h_eq ↦ hw.nonempty.firstEdge_notMem_tail hnd ?_
  rw [h_eq, ← hw.tail_lastEdge]
  exact Nonempty.lastEdge_mem (tail_nonempty hw)

lemma IsPrefix.eq_or_isPrefix_of_cons {w₁ w₂ : WList α β} (hsf : w₁.IsPrefix w₂) :
    w₁ = w₂ ∨ w₂.Nonempty ∧ w₁.IsPrefix w₂.dropLast := by
  match hsf with
  | .nil w => exact w.nil_or_nonempty.imp (Nil.eq_nil_first · |>.symm) (by simp)
  | .cons x e w₁ w₂ h =>
    obtain rfl | hne := eq_or_ne w₁ w₂
    · simp
    obtain h := h.eq_or_isPrefix_of_cons.resolve_left hne
    obtain ⟨v, rfl⟩ | hnem := w₂.exists_eq_nil_or_nonempty
    · simp [hne] at h
    rw [hnem.dropLast_cons]
    exact Or.inr <| ⟨by simp, h.2.cons ..⟩

lemma IsPrefix.recOfDropLast {P : WList α β → Prop} (h : ∀ w, P w → P w.dropLast) {w₁ w₂}
    (hw₂ : P w₂) (hpf : w₁.IsPrefix w₂) : P w₁ := by
  obtain rfl | ⟨hne, hpf⟩ := hpf.eq_or_isPrefix_of_cons
  · exact hw₂
  have := hne.length_pos
  have : w₂.dropLast.length < w₂.length := by
    rw [dropLast_length]
    omega
  exact hpf.recOfDropLast h (h w₂ hw₂)
termination_by w₂.length

-- lemma Nontrivial.lastEdge_mem_tail (hw : w.Nontrivial) : hw.nonempty.lastEdge ∈ w.tail.edge := by
--   rw [tail_lastE]
  -- cases hw withhC.isWalk.edgeSet_subset
  -- | cons_cons u e v f w =>
  --   simp

    -- Nonempty.lastEdge w (show w.Nonempty by rw [WList.nonempty_iff_]) ∈ w.tail.edge := sorry




@[simp]
lemma take_length (w : WList α β) (n : ℕ) : (w.take n).length = min n w.length := by
  induction n generalizing w with
  | zero => simp
  | succ n IH => cases w with simp [take, IH]

@[simp]
lemma take_length_le (w : WList α β) (n : ℕ) : (w.take n).length ≤ n := by simp

@[simp]
lemma take_length_le' (w : WList α β) (n : ℕ) : (w.take n).length ≤ w.length := by simp

@[simp]
lemma take_eq_self (w : WList α β) : w.take w.length = w := by
  induction w <;> simp_all

@[simp]
lemma take_first (w : WList α β) (n : ℕ) : (w.take n).first = w.first := by
  cases n with
  | zero => simp
  | succ n =>
    cases w with
    | nil => simp
    | cons => simp

@[simp]
lemma take_last (w : WList α β) (n : ℕ) : (w.take n).last = w.get n := by
  induction n generalizing w with
  | zero => simp [get_zero]
  | succ n IH =>
    cases w with
    | nil => simp
    | cons x e w =>
      simp only [take_cons_succ, last_cons, get_cons_add]
      exact IH w

@[simp]
lemma take_vertex (w : WList α β) (n : ℕ) : (w.take n).vertex = w.vertex.take (n + 1) := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.take_vertex n]

@[simp]
lemma take_edge (w : WList α β) (n : ℕ) : (w.take n).edge = w.edge.take n := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.take_edge n]

lemma take_concat (w : WList α β) (e : β) (x : α) (n : ℕ) :
    (w.concat e x).take n = if n ≤ w.length then w.take n else w.concat e x := by
  match w, n with
  | nil x, 0 => simp
  | nil x, n + 1 => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 =>
    simp only [cons_concat, take_cons_succ, take_concat, cons_length, add_le_add_iff_right]
    split_ifs with h <;> rfl

@[simp]
lemma take_append_length {w₁ w₂ : WList α β} (heq : w₁.last = w₂.first) :
    (w₁ ++ w₂).take w₁.length = w₁ := by
  match w₁ with
  | .nil u => simp_all
  | .cons u e w =>
    simp only [cons_append, cons_length, take_cons_succ, cons.injEq, true_and]
    simp only [last_cons] at heq
    exact w.take_append_length heq

@[simp]
lemma take_take (w : WList α β) (m n : ℕ) : (w.take n).take m = w.take (min m n) := by
  match w, m, n with
  | nil x, m, n => simp
  | cons x e w, 0, n => simp
  | cons x e w, m + 1, 0 => simp
  | cons x e w, m + 1, n + 1 => simp [w.take_take m n]

lemma take_take_comm (w : WList α β) (m n : ℕ) : (w.take n).take m = (w.take m).take n := by
  rw [take_take w m n, take_take w n m, min_comm]

@[gcongr] lemma IsPrefix.take (h : w₁.IsPrefix w₂) (n : ℕ) : (w₁.take n).IsPrefix (w₂.take n) := by
  induction h generalizing n with
  | nil w => simp_rw [take_nil, nil_isPrefix_iff, take_first]
  | cons x e w₁ w₂ h ih =>
    cases n
    · simp
    simp only [take_cons_succ]
    exact (ih _).cons x e

@[simp]
lemma drop_length (w : WList α β) (n : ℕ) : (w.drop n).length = w.length - n := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.drop_length n]

lemma drop_eq_nil_of_length_le {w : WList α β} {n} (h : w.length ≤ n) :
    w.drop n = nil w.last := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp at h
  | cons x e w, n + 1 =>
    simp_all only [cons_length, add_le_add_iff_right, drop_cons_succ, last_cons]
    exact drop_eq_nil_of_length_le h

@[simp]
lemma drop_length_eq (w : WList α β) : w.drop w.length = nil w.last :=
  drop_eq_nil_of_length_le <| refl _

@[simp]
lemma drop_first (w : WList α β) (n : ℕ) : (w.drop n).first = w.get n := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.drop_first (by simpa)]

lemma drop_first_of_length_lt (h : w.length < n) : (w.drop n).first = w.last := by
  rw [drop_eq_nil_of_length_le (by omega)]
  simp

@[simp]
lemma drop_last (w : WList α β) (n : ℕ) : (w.drop n).last = w.last := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.drop_last n]

@[simp]
lemma drop_vertex (w : WList α β) (hn : n ≤ w.length) : (w.drop n).vertex = w.vertex.drop n := by
  induction n generalizing w
  case zero => simp
  case succ n IH =>
    cases w with
    | nil => simp at hn
    | cons x e w =>
      simp only [cons_length, add_le_add_iff_right, drop_cons_succ, cons_vertex,
        drop_succ_cons] at hn ⊢
      exact IH _ hn

@[simp]
lemma drop_edge (w : WList α β) (n : ℕ) : (w.drop n).edge = w.edge.drop n := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.drop_edge n]

lemma drop_concat_comm {w : WList α β} {n} (hn : n ≤ w.length) :
    (w.concat e x).drop n = (w.drop n).concat e x := by
  match w, n with
  | _, 0 => simp
  | .nil u_1, n_2 + 1 => simp at hn
  | .cons v f w, n + 1 =>
    simp only [cons_concat, drop_cons_succ]
    simp only [cons_length, add_le_add_iff_right] at hn
    exact w.drop_concat_comm hn

-- @[simp]
-- lemma drop_concat (w : WList α β) (e : β) (x : α) (n : ℕ) :
--     (w.concat e x).drop n = if n ≤ w.length then w.drop n else nil x := by
--   split_ifs with h
--   · induction n generalizing w
--     case zero => simp
--     case succ n IH =>
--       cases w with
--       | nil => simp at h
--       | cons u f w =>
--         simp only [drop_cons_succ, cons_concat, cons_length, Nat.add_le_add_iff_right] at h ⊢
--         rw [IH _ h]
--   · rw [drop_eq_nil_of_length_le]
--     simp only [concat_length, not_le] at h
--     omega

@[simp]
lemma drop_append_length (w₁ w₂ : WList α β) : (w₁ ++ w₂).drop w₁.length = w₂ := by
  match w₁ with
  | .nil u => simp
  | .cons u e w =>
    simp only [cons_append, cons_length, drop_cons_succ]
    exact w.drop_append_length w₂

-- @[simp]
-- lemma drop_append (w₁ w₂ : WList α β) (n : ℕ) :
--     (w₁ ++ w₂).drop n = if n ≤ w₁.length then w₁.drop n ++ w₂ else w₂.drop (n - w₁.length) := by
--   split_ifs with h
--   · induction n generalizing w₁
--     case zero => simp
--     case succ n IH =>
--       cases w₁ with
--       | nil => simp
--       | cons x e w₁ =>
--         simp only [drop_cons_succ, cons_append, cons_length, Nat.add_le_add_iff_right] at h ⊢
--         rw [IH _ h]
--   · induction w₁ generalizing n
--     case nil => simp
--     case cons x e w₁ ih =>
--       simp only [cons_append, cons_length, drop_cons_succ]
--       have : n > w₁.length + 1 := by omega
--       rw [ih (by omega)]
--       simp [Nat.sub_add_eq]

@[simp]
lemma drop_drop (w : WList α β) (m n : ℕ) : (w.drop n).drop m = w.drop (m + n) := by
  match w, n, m with
  | nil x, n, m => simp
  | cons x e w, 0, m => simp
  | cons x e w, n + 1, m =>
    rw [← add_assoc]
    simp [w.drop_drop m n]

lemma drop_drop_comm (m n : ℕ) : (w.drop m).drop n = (w.drop n).drop m := by
  rw [drop_drop, drop_drop, Nat.add_comm]

lemma get_append_add (w₁ w₂ : WList α β) (m : ℕ) :
    (w₁ ++ w₂).get (w₁.length + m) = w₂.get m := by
  rw [← drop_first, Nat.add_comm w₁.length m, ← drop_drop, drop_append_length, drop_first]

-- lemma take_reverse (w : WList α β) (n : ℕ) :
--     (w.reverse).take n = (w.drop ((w.length + 1) - n)).reverse := by
--   match w, n with
--   | nil x, n => simp
--   | cons x e w, 0 => simp
--   | cons x e w, n + 1 => simp [w.take_reverse n]

@[simp]
lemma take_drop (w : WList α β) (n : ℕ) : w.take n ++ w.drop n = w := by
  match w, n with
  | nil x, n => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => simp [w.take_drop n]

@[simp]
lemma dropLast_take {w : WList α β} {n} (hn : n ≤ w.length) :
    (w.take n).dropLast = w.take (n - 1) := by
  match w, n with
  | nil x, _ => simp
  | cons x e w, 0 => simp
  | cons x e (nil y), n + 1 => simp_all
  | cons x e (cons y f w), 1 => simp
  | cons x e (cons y f w), n + 1 + 1 =>
    simp only [take_cons_succ, dropLast_cons_cons, add_tsub_cancel_right, cons.injEq, true_and]
    rw [← take_cons_succ, dropLast_take (by simpa using hn)]
    simp

@[simp]
lemma drop_one (w : WList α β) : w.drop 1 = w.tail := by
  cases w <;> simp [drop, tail]

@[simp]
lemma drop_length_eq_zero_iff (w : WList α β) (n : ℕ) : (w.drop n).length = 0 ↔ w.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [drop_length, Nat.sub_eq_zero_iff_le] at h
    omega
  rw [drop_eq_nil_of_length_le h, nil_length]

-- lemma take_drop_comm (w : WList α β) (m n : ℕ) :
--     (w.take m).drop n = (w.drop n).take (m - n) := by
--   by_cases h : n ≤ m
--   · induction n generalizing m w
--     case zero => simp
--     case succ n IH =>
--       cases m with
--       | zero => simp at h
--       | succ m =>
--         cases w with
--         | nil => simp [take, drop]
--         | cons x e w =>
--           simp only [take_cons_succ, drop_cons_succ, cons_length]
--           have : n ≤ m := by omega
--           rw [IH _ this, drop_cons_succ, take_cons_succ]
--           simp [Nat.sub_succ]
--   · have hlt : m < n := by omega
--     rw [Nat.sub_eq_zero_of_le (by omega), take_zero]
--     by_cases hw : m ≤ w.length
--     · have : n > (w.take m).length := by
--         rw [take_length]
--         omega
--       rw [drop_eq_nil_of_length_le (by omega), take_last _ _ hw]
--       simp
--     · have : w.length < m := by omega
--       rw [take_eq_self_of_length_le (by omega), drop_eq_nil_of_length_le]
--       · simp
--       · omega

/-! ### Relationships with prefixUntil and suffixFrom -/

lemma IsPrefix.take_eq (h : w₁.IsPrefix w₂) : w₂.take w₁.length = w₁ := by
  induction h
  case nil => simp
  case cons x e w₁ w₂ h ih => simp [take_cons_succ, ih]

lemma take_isPrefix (w : WList α β) (n : ℕ) : (w.take n).IsPrefix w := by
  match w, n with
  | nil x, _ => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => apply (take_isPrefix w n).cons

lemma IsPrefix.eq_take_length {w₁ w₂ : WList α β} (h : w₁.IsPrefix w₂) :
    w₁ = w₂.take w₁.length := match h with
  | .nil w => by simp
  | .cons x e w₁ w₂ h => by
    simp only [cons_length, take_cons_succ, cons.injEq, true_and]
    exact h.eq_take_length

lemma drop_isSuffix (w : WList α β) (n : ℕ) : (w.drop n).IsSuffix w := by
  match w, n with
  | nil x, _ => simp
  | cons x e w, 0 => simp
  | cons x e w, n + 1 => apply (drop_isSuffix w n).cons

lemma drop_isSuffix_drop {m n : ℕ} (hmn : m ≤ n) : (w.drop n).IsSuffix (w.drop m) := by
  rw [← Nat.add_sub_of_le hmn, Nat.add_comm]
  simpa [drop_drop, drop_drop_comm] using drop_isSuffix (w.drop m) (n - m)

lemma IsSuffix.eq_drop_length {w₁ w₂ : WList α β} (h : w₁.IsSuffix w₂) :
    w₁ = w₂.drop (w₂.length - w₁.length) := match h with
  | .nil w => by simp
  | .concat e x w₁ w₂ h => by
    simp only [concat_length, reduceSubDiff]
    rw [drop_concat_comm (by omega)]
    congr 1
    exact h.eq_drop_length

@[gcongr] lemma IsPrefix.drop (h : w₁.IsPrefix w₂) {n : ℕ} (hn : n ≤ w₁.length) :
    (w₁.drop n).IsPrefix (w₂.drop n) := by
  induction h generalizing n with
  | nil w =>
    match n with
    | 0 => simp
    | n + 1 => grind [nil_length]
  | cons x e w₁ w₂ h ih =>
    match n with
    | 0 => simpa [drop_zero] using h.cons x e
    | m + 1 =>
      simp only [drop_cons_succ]
      exact ih (by simpa using hn)

@[gcongr] lemma IsSuffix.drop (h : w₁.IsSuffix w₂) (n : ℕ) : (w₁.drop n).IsSuffix (w₂.drop n) := by
  rw [h.eq_drop_length, drop_drop]
  exact drop_isSuffix_drop (w := w₂) (m := n) (n := n + (w₂.length - w₁.length)) (le_add_right n _)

@[gcongr] lemma IsInfix.drop (h : w₁.IsInfix w₂) {n : ℕ} (hn : n ≤ w₁.length) :
    (w₁.drop n).IsInfix (w₂.drop n) := by
  rw [isInfix_iff_exists_isPrefix_isSuffix] at h ⊢
  obtain ⟨w, h₁, h₂⟩ := h
  use w.drop n, h₁.drop hn, h₂.drop n

@[simp]
lemma prefixUntilVertex_take [DecidableEq α] {w : WList α β} (hx : x ∈ w) {n} (hn : w.idxOf x ≤ n)
    (hn' : n ≤ w.length) : (w.take n).prefixUntilVertex x = w.prefixUntilVertex x := by
  match w, n with
  | nil x, n => simp
  | cons y e w, 0 =>
    simp only [nonpos_iff_eq_zero, idxOf_eq_zero_iff, first_cons] at hn
    simp [prefixUntilVertex, hn.symm]
  | cons y e w, n + 1 =>
    simp_all only [mem_cons_iff, cons_length, add_le_add_iff_right, take_cons_succ,
      prefixUntilVertex_cons]
    split_ifs with hyx
    · subst y
      simp
    simp only [cons.injEq, true_and]
    apply prefixUntilVertex_take (hx.resolve_left (hyx ·.symm)) ?_ (by omega)
    simpa [idxOf_cons_ne hyx] using hn

-- @[simp]
-- lemma suffixFromVertex_drop [DecidableEq α] {w : WList α β} (hx : x ∈ w) (hn : n ≤ w.idxOf x) :
--     (w.drop n).suffixFromVertex x = w.suffixFromVertex x := by
--   match w, n with
--   | nil x, n => simp
--   | cons y e w, 0 => simp
--   | cons y e w, n + 1 =>
--     simp_all only [mem_cons_iff, suffixFromVertex, drop_cons_succ, suffixFrom_cons]
--     split_ifs with hyx
--     · subst y
--       simp

-- lemma drop_suffixFrom [DecidablePred P] (w : WList α β) (h : ∃ u ∈ w, P u) :
--     w.drop ((w.length + 1) - (w.suffixFrom P).length) = w.suffixFrom P := by
--   -- This requires more careful calculation of the index
--   sorry

-- lemma prefixUntil_take [DecidablePred P] (w : WList α β) (n : ℕ) (hn : n ≤ w.length)
--     (h : ∃ u ∈ w.take n, P u) :
--     (w.take n).prefixUntil P = w.prefixUntil P := by
--   have hpfx := prefixUntil_isPrefix w P
--   have hpfx' := prefixUntil_isPrefix (w.take n) P
--   refine hpfx'.eq_of_length_ge ?_
--   rw [hpfx.length_le, take_length]
--   omega

-- lemma suffixFrom_drop [DecidablePred P] (w : WList α β) (n : ℕ) (hn : n ≤ w.length)
--     (h : ∃ u ∈ w.drop n, P u) :
--     (w.drop n).suffixFrom P = w.suffixFrom P := by
--   -- This requires showing that the first occurrence of P in w.drop n is the same as in w
--   sorry

-- @[simp]
-- lemma dropLast_prefixUntil [DecidablePred P] (w : WList α β) (hne : w.Nonempty)
--     (h : ∃ u ∈ w.dropLast, P u) :
--     (w.dropLast).prefixUntil P = w.prefixUntil P := by
--   have hpfx := prefixUntil_isPrefix w P
--   have hpfx' := prefixUntil_isPrefix w.dropLast P
--   refine hpfx'.eq_of_length_ge ?_
--   rw [hpfx.length_le, dropLast_length]
--   omega

-- @[simp]
-- lemma dropLast_suffixFrom [DecidablePred P] (w : WList α β) (hne : w.Nonempty)
--     (h : ∃ u ∈ w.dropLast, P u) :
--     (w.dropLast).suffixFrom P = w.suffixFrom P := by
--   -- This requires more careful handling
--   sorry

-- @[simp]
-- lemma prefixUntilVertex_dropLast [DecidableEq α] (w : WList α β) (x : α) (hx : x ∈ w.dropLast)
--     (hne : w.Nonempty) :
--     (w.dropLast).prefixUntilVertex x = w.prefixUntilVertex x := by
--   have hxw : x ∈ w := by
--     rw [mem_iff_eq_mem_dropLast_or_eq_last] at hx
--     exact hx.elim id (fun heq => heq ▸ last_mem)
--   rw [← take_prefixUntilVertex w x hxw, ← take_prefixUntilVertex w.dropLast x hx]
--   rw [take_dropLast]
--   exact hne.length_pos.le

-- @[simp]
-- lemma suffixFromVertex_dropLast [DecidableEq α] (w : WList α β) (x : α) (hx : x ∈ w.dropLast)
--     (hne : w.Nonempty) :
--     (w.dropLast).suffixFromVertex x = w.suffixFromVertex x := by
--   -- This requires showing the index is the same
--   sorry

lemma idxOf_eq_length_prefixUntilVertex [DecidableEq α] (hx : x ∈ w) :
    w.idxOf x = (w.prefixUntilVertex x).length := by
  induction w with | nil => simp_all [prefixUntilVertex] | cons u e w ih =>
  obtain rfl | hu := eq_or_ne x u
  · simp [prefixUntilVertex]
  simp only [mem_cons_iff, hu, false_or] at hx
  simp only [hx, prefixUntilVertex, forall_const, ne_eq, hu.symm, not_false_eq_true, idxOf_cons_ne,
    prefixUntil_cons, ↓reduceIte, cons_length, Nat.add_right_cancel_iff] at ih ⊢
  assumption

lemma prefixUntilVertex_idxOf [DecidableEq α] (hx : x ∈ w) (hle : w.idxOf y ≤ w.idxOf x) :
    w.idxOf y = (w.prefixUntilVertex x).idxOf y := by
  simp only [prefixUntilVertex]
  fun_induction WList.prefixUntil with simp_all [idxOf_eq_zero_iff]
  | case3 u e w hne IH =>
    replace hx : x ∈ w := by tauto
    obtain rfl | hne' := em (u = y) <;> simp_all

lemma suffixFromVertex_index [DecidableEq α] (hx : x ∈ w) (hle : w.idxOf x ≤ w.idxOf y) :
    w.idxOf y = (w.suffixFromVertex x).idxOf y + w.idxOf x := by
  simp only [suffixFromVertex]
  fun_induction WList.suffixFrom with simp_all
  | case3 u e w hne IH =>
    replace hx : x ∈ w := by tauto
    obtain (rfl|hne') := em (u = y) <;> simp_all
    omega

lemma prefixUntilVertex_tail [DecidableEq α] (w : WList α β) (hv : v ≠ w.first) (hvw : v ∈ w) :
    w.tail.prefixUntilVertex v = (w.prefixUntilVertex v).tail := by
  induction w with simp_all
  | cons u e w IH =>
    simp only [prefixUntilVertex]
    fun_induction WList.prefixUntil with
    | case1 | case2 => simp_all; split_ifs <;> simp
    | case3 x f w hne IH =>
      replace hvw : v ∈ w := by simp at hvw; tauto
      simp [hvw] at IH
      split_ifs at IH <;> [tauto; skip]
      simp_all

end WList

end

/-! ## Cutting at predicates -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w' w₀ w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β}

namespace WList

section vertex

variable {P : α → Prop} [DecidablePred P]
lemma prefixUntil_eq_nil (hP : P w.first) : w.prefixUntil P = nil w.first := by
  match w with
  | .nil u => rfl
  | .cons u e w' => simpa [prefixUntil]

@[simp]
lemma prefixUntil_first (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntil P).first = w.first := by
  cases w with simp [apply_ite]

-- @[simp, grind .]
lemma prefixUntil_prop_last_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    P (w.prefixUntil P).last ↔ ∃ x ∈ w, P x := by
  induction w with | nil u => simp | cons u e w ih => grind

lemma prefixUntil_prop_last (h : ∃ u ∈ w, P u) : P (w.prefixUntil P).last :=
  prefixUntil_prop_last_iff .. |>.mpr h

lemma prefixUntil_not_prop (hx : x ∈ w.prefixUntil P) (hne : (w.prefixUntil P).last ≠ x) :
    ¬ P x := by
  induction w with
  | nil u => simp_all
  | cons u e W ih =>
    refine (em (P u)).elim (fun _ ↦ by simp_all) fun hu ↦ ?_
    rw [prefixUntil_cons, ite_eq_right hu, mem_cons_iff] at hx
    cases hx <;> simp_all

lemma prefixUntil_last_eq_of_prop (hv : v ∈ w.prefixUntil P) (hvP : P v) :
    (w.prefixUntil P).last = v := by
  by_contra! hvne
  exact prefixUntil_not_prop hv hvne hvP

lemma Nonempty.prefixUntil_nil_iff (hw : w.Nonempty) : (w.prefixUntil P).Nil ↔ P w.first := by
  induction w with | nil => simp at hw | cons => simp [apply_ite]

lemma Nonempty.prefixUntil_nonempty_iff (hw : w.Nonempty) :
    (w.prefixUntil P).Nonempty ↔ ¬ P w.first := by
  simp [← hw.prefixUntil_nil_iff (P := P)]

lemma prefixUntil_isPrefix (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntil P).IsPrefix w := by
  induction w with
  | nil => simp
  | cons u e W ih =>
    by_cases hP : P u
    · simp [hP]
    simpa [hP] using ih.cons u e

lemma prefixUntil_isPrefix_of_prop {w' : WList α β} (hw' : w'.IsPrefix w) (h : ∃ u ∈ w', P u) :
    (w.prefixUntil P).IsPrefix w' := by
  induction hw' with
  | nil w =>
    simp only [mem_nil_iff, exists_eq_left] at h
    simp [prefixUntil_eq_nil h]
  | cons x e w₁ w₂ h ih =>
    simp only [mem_cons_iff, exists_eq_or_imp] at h
    obtain hPx | hPx := em (P x)
    · simp [hPx]
    replace h := h.resolve_left hPx
    simp only [prefixUntil_cons, hPx, ↓reduceIte]
    exact (ih h).cons ..

lemma prefixUntil_last_eq_iff_prop (h : ∃ u ∈ w, P u) :
    P v ∧ v ∈ w.prefixUntil P ↔ (w.prefixUntil P).last = v := by
  refine ⟨fun ⟨hvP, hv⟩ ↦ prefixUntil_last_eq_of_prop hv hvP, ?_⟩
  rintro rfl
  exact ⟨prefixUntil_prop_last h, last_mem⟩

lemma prefixUntil_inter_eq_last [DecidablePred (· ∈ S)] (h : ∃ u ∈ w, u ∈ S) :
    S ∩ V(w.prefixUntil (· ∈ S)) = {(w.prefixUntil (· ∈ S)).last} := by
  ext x
  simp only [Set.mem_inter_iff, mem_vertexSet_iff, mem_singleton_iff]
  rwa [eq_comm, w.prefixUntil_last_eq_iff_prop]

@[simp]
lemma prefixUntil_eq_self_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.prefixUntil P = w ↔ ∀ u ∈ w.vertex.dropLast, ¬ P u := by
  induction w with
  | nil u => simp
  | cons u e w ih => grind [cons_vertex, dropLast_cons_of_ne_nil]

lemma prefixUntil_eq_self_of_forall (h : ∀ u ∈ w, ¬ P u) : w.prefixUntil P = w :=
  (prefixUntil_eq_self_iff ..).mpr <| fun u hu ↦ h u <| w.vertex.dropLast_subset hu

lemma prefixUntil_concat_of_exists {w : WList α β} (h : ∃ u ∈ w, P u) :
    (w.concat e x).prefixUntil P = w.prefixUntil P := by
  match w with
  | nil u => simp_all
  | cons u e w =>
    by_cases hP : P u
    · simp [hP]
    simp_all only [mem_cons_iff, exists_eq_or_imp, false_or, cons_concat, prefixUntil_cons,
      ↓reduceIte, cons.injEq, true_and]
    exact prefixUntil_concat_of_exists h

lemma prefixUntil_concat_of_forall {w : WList α β} (h : ∀ u ∈ w, ¬ P u) :
    (w.concat e x).prefixUntil P = w.concat e x := by
  match w with
  | nil u => simp_all
  | cons u e w =>
    simp_all only [mem_cons_iff, forall_eq_or_imp, cons_concat, prefixUntil_cons, ↓reduceIte,
      cons.injEq, true_and]
    exact prefixUntil_concat_of_forall h.2

lemma prefixUntil_concat (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.concat e x).prefixUntil P = if w.vertex.all (¬ P ·) then w.concat e x
    else w.prefixUntil P := by
  split_ifs with h
  · exact prefixUntil_concat_of_forall (by simpa using h)
  · exact prefixUntil_concat_of_exists (by simpa using h)

lemma IsPrefix.prefixUntil_eq_prefixUntil_of_exists (hw' : w'.IsPrefix w)
    (h : ∃ u ∈ w', P u) : w'.prefixUntil P = w.prefixUntil P := by
  refine IsPrefix.antisymm ?_ ?_
  · refine prefixUntil_isPrefix_of_prop (prefixUntil_isPrefix_of_prop hw' h) ?_
    obtain ⟨u, hu, hPu⟩ := h
    exact ⟨(w.prefixUntil P).last, last_mem, prefixUntil_prop_last ⟨u, hw'.mem hu, hPu⟩⟩
  exact prefixUntil_isPrefix_of_prop ((prefixUntil_isPrefix ..).trans hw')
    ⟨(w'.prefixUntil P).last, last_mem, prefixUntil_prop_last h⟩

lemma prefixUntil_eq_of_prefix {w' : WList α β} (hP : ∃ u ∈ w, P u)
    (h : w'.IsPrefix (w.prefixUntil P)) (hl : (w.prefixUntil P).last ∈ w') :
    w.prefixUntil P = w' := by
  refine IsPrefix.antisymm ?_ h
  refine prefixUntil_isPrefix_of_prop (h.trans (prefixUntil_isPrefix ..)) ?_
  use (w.prefixUntil P).last, hl, prefixUntil_prop_last hP

lemma prefixUntil_vertex_dropLast_not_prop (hx : x ∈ (w.prefixUntil P).vertex.dropLast) :
    ¬ P x := by
  induction w with
  | nil u => simp at hx
  | cons u e w ih =>
    by_cases hPu : P u
    · simp [hPu] at hx
    simp [List.dropLast_cons_of_ne_nil vertex_ne_nil, List.mem_cons, hPu] at hx
    grind

/-- The internal vertices of `cons x e (w.prefixUntil P)` are exactly the `dropLast` vertices of
the prefix, so none of them satisfy `P`. -/
lemma disjoint_internalVertexSet_cons_prefixUntil
    (w : WList α β) (P : α → Prop) [DecidablePred P] (x : α) (e : β) :
    Disjoint (cons x e (w.prefixUntil P)).internalVertexSet {y | P y} := by
  refine disjoint_left.2 fun y hy hyP ↦ ?_
  simp only [internalVertexSet, mem_ofPred] at hy
  exact prefixUntil_vertex_dropLast_not_prop hy hyP

/-- The first vertex of a nonempty walk belongs to `vertex.dropLast`. -/
lemma Nonempty.mem_first_vertex_dropLast (hw : w.Nonempty) : w.first ∈ w.vertex.dropLast := by
  cases hw with
  | cons x e w => simp [List.dropLast_cons_of_ne_nil vertex_ne_nil]

/-- The first vertex of a nontrivial walk belongs to `vertex.dropLast`. -/
lemma Nontrivial.mem_first_vertex_dropLast (hw : w.Nontrivial) : w.first ∈ w.vertex.dropLast :=
  hw.nonempty.mem_first_vertex_dropLast

/-- The first vertex of a nontrivial `prefixUntil P` does not satisfy `P`. -/
lemma Nontrivial.prefixUntil_not_prop_first {w : WList α β} {P : α → Prop} [DecidablePred P]
    (h : (w.prefixUntil P).Nontrivial) : ¬ P (w.prefixUntil P).first :=
  prefixUntil_vertex_dropLast_not_prop h.mem_first_vertex_dropLast

/-- The left endpoint of any directed edge of `w.prefixUntil P` fails `P`. -/
lemma DInc.not_prop_left_of_prefixUntil {w : WList α β} {P : α → Prop} [DecidablePred P]
    (h : (w.prefixUntil P).DInc e x y) : ¬ P x :=
  prefixUntil_vertex_dropLast_not_prop h.left_mem_vertex_dropLast

/-- On a nontrivial walk, the second vertex is internal. -/
lemma Nontrivial.second_mem_internalVertexSet (hw : w.Nontrivial) :
    w.second ∈ w.internalVertexSet := by
  obtain ⟨x, e, w', rfl⟩ := hw.nonempty.exists_cons
  rw [cons_nontrivial_iff] at hw
  simpa [internalVertexSet] using hw.mem_first_vertex_dropLast

/-- If `w` is nontrivial and its internal vertices avoid the `P`-points, then no directed edge of
`w` has both ends satisfying `P`.

`Nontrivial` is essential: a single edge between two `P`-points has empty internal set. -/
lemma Nontrivial.not_prop_both_of_dInc {P : α → Prop} (hw : w.Nontrivial)
    (hdisj : Disjoint w.internalVertexSet {z | P z}) (h : w.DInc e x y) : ¬ (P x ∧ P y) := by
  rintro ⟨hxP, hyP⟩
  obtain ⟨u, f, w', rfl⟩ := hw.nonempty.exists_cons
  obtain ⟨rfl, rfl, rfl⟩ | h := dInc_cons_iff.mp h
  · exact hdisj.notMem_of_mem_left (by simpa using hw.second_mem_internalVertexSet) hyP
  · exact hdisj.notMem_of_mem_left (by
      simpa [internalVertexSet] using h.left_mem_vertex_dropLast) hxP

lemma vertex_prefixUntil (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntil P).vertex = w.vertex.take (w.vertex.findIdx P + 1) := by
  induction w with
  | nil u => simp
  | cons u e w ih => by_cases hPu : P u <;> simp [hPu, ih, findIdx_cons]



lemma prefixUntilVertex_cons_of_ne [DecidableEq α] (w : WList α β) (hne : x ≠ y) (e : β) :
    (cons x e w).prefixUntilVertex y = cons x e (w.prefixUntilVertex y) := by
  simpa [prefixUntilVertex]


lemma prefixUntilVertex_isPrefix [DecidableEq α] (w : WList α β) (x : α) :
    (w.prefixUntilVertex x).IsPrefix w := prefixUntil_isPrefix ..

lemma prefixUntil_eq_prefixUntilVertex_last [DecidableEq α] (h : ∃ u ∈ w, P u) :
    w.prefixUntilVertex (w.prefixUntil P).last = w.prefixUntil P := by
  let P' := (· = (w.prefixUntil P).last)
  refine prefixUntil_eq_of_prefix ⟨(w.prefixUntil P).last, (prefixUntil_isPrefix ..).mem
    last_mem, rfl⟩ ?_ ?_
  · refine prefixUntil_isPrefix_of_prop (prefixUntil_isPrefix ..)
      ⟨(w.prefixUntil P').last, last_mem, ?_⟩
    rw [prefixUntil_prop_last (P := P')
      ⟨(w.prefixUntil P).last, (prefixUntil_isPrefix ..).mem last_mem, rfl⟩]
    exact prefixUntil_prop_last h
  convert last_mem using 1
  exact prefixUntil_prop_last (P := P')
    ⟨(w.prefixUntil P).last, (prefixUntil_isPrefix ..).mem last_mem, rfl⟩

lemma prefixUntil_eq_prefixUntilVertex_last_of_nodup [DecidableEq α] (hnd : w.vertex.Nodup) :
    w.prefixUntilVertex (w.prefixUntil P).last = w.prefixUntil P := by
  obtain h | h := em (∃ u ∈ w, P u)
  · exact prefixUntil_eq_prefixUntilVertex_last h
  rw [prefixUntil_eq_self_of_forall (by simpa using h)]
  refine (prefixUntilVertex_isPrefix w w.last).eq_of_last_mem hnd ?_
  convert (last_mem : (w.prefixUntil (· = w.last)).last ∈ w.prefixUntil (· = w.last)) using 1
  · rfl
  exact (prefixUntil_prop_last (P := (· = w.last)) ⟨w.last, last_mem, rfl⟩).symm

@[simp]
lemma prefixUntilVertex_last [DecidableEq α] (hxw : x ∈ w) : (w.prefixUntilVertex x).last = x :=
  prefixUntil_prop_last (P := (· = x)) ⟨_, hxw, rfl⟩

@[simp]
lemma prefixUntilVertex_first (w : WList α β) (x) [DecidableEq α] :
    (w.prefixUntilVertex x).first = w.first :=
  prefixUntil_first ..

@[simp]
lemma prefixUntilVertex_length [DecidableEq α] (hx : x ∈ w) :
    (w.prefixUntilVertex x).length = w.idxOf x := by
  induction w with | nil => simp_all [prefixUntilVertex] | cons u e w ih =>
  obtain rfl | hu := eq_or_ne x u
  · simp [prefixUntilVertex]
  simp_all [prefixUntilVertex, hu.symm, idxOf_cons_ne hu.symm]

-- lemma prefixUntilVertex_index_iff [DecidableEq α] (hx : x ∈ w) (hy : y ∈ w) :
--     y ∈ w.prefixUntilVertex x ↔  w.idxOf y ≤ w.idxOf x := by
--   simp only [prefixUntilVertex]
--   fun_induction WList.prefixUntil with simp_all [idxOf_eq_zero_iff]
--   | case3 u e w hne IH =>
--     obtain (rfl | hne') := em (u = y)
--     · simp
--     simp_all
--     tauto



@[simp]
lemma suffixFrom_last (w : WList α β) : (w.suffixFrom P).last = w.last := by
  induction w with simp_all [apply_ite]

-- @[simp, grind .]
lemma suffixFrom_prop_first_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    P (w.suffixFrom P).first ↔ ∃ x ∈ w, P x := by
  induction w with | nil u => simp | cons u e w ih => grind

lemma suffixFrom_prop_first {w : WList α β} (h : ∃ u ∈ w, P u) : P (w.suffixFrom P).first :=
  suffixFrom_prop_first_iff .. |>.mpr h


lemma suffixFrom_eq_nil_of_forall {w : WList α β} (h : ∀ u ∈ w, ¬ P u) :
    w.suffixFrom P = nil w.last := by
  match w with
  | nil u => simp
  | cons u e w =>
    simp only [mem_cons_iff, forall_eq_or_imp] at h
    simp only [suffixFrom_cons, h.1, ↓reduceIte, last_cons]
    exact suffixFrom_eq_nil_of_forall h.2

lemma suffixFrom_eq_nil_iff : w.suffixFrom P = nil w.last ↔ ∀ u ∈ w.vertex.dropLast, ¬ P u := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    rw [suffixFrom_cons]
    split_ifs with hpu <;> simp [hpu, List.dropLast_cons_of_ne_nil vertex_ne_nil, ih]

lemma suffixFrom_eq_self_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.suffixFrom P = w ↔ w.Nil ∨ P w.first := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    by_cases hPu : P u
    · simp [hPu]
    simp only [suffixFrom_cons, hPu, ↓reduceIte, first_cons, not_nil_cons, or_self, iff_false]
    grind [w.suffixFrom_isSuffix P |>.isSublist.length_le]

lemma suffixFrom_concat_of_forall (w : WList α β) (P : α → Prop) [DecidablePred P]
    (h : ∀ u ∈ w, ¬ P u) : (w.concat e x).suffixFrom P = nil x := by
  match w with
  | nil u => simp_all
  | cons u e w =>
    simp_all only [mem_cons_iff, forall_eq_or_imp, cons_concat, suffixFrom_cons, ↓reduceIte]
    exact suffixFrom_concat_of_forall w P h.2

lemma suffixFrom_concat_of_exists (w : WList α β) (P : α → Prop) [DecidablePred P]
    (h : ∃ u ∈ w, P u) : (w.concat e x).suffixFrom P = (w.suffixFrom P).concat e x := by
  match w with
  | nil u => simp_all
  | cons u e w =>
    by_cases hP : P u
    · simp [hP]
    simp_all only [mem_cons_iff, exists_eq_or_imp, false_or, cons_concat, suffixFrom_cons,
      ↓reduceIte]
    exact suffixFrom_concat_of_exists w P h

lemma suffixFrom_concat (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.concat e x).suffixFrom P = if w.vertex.all (¬ P ·) then nil x
    else (w.suffixFrom P).concat e x := by
  split_ifs with h
  · exact suffixFrom_concat_of_forall w P (by simpa using h)
  · exact suffixFrom_concat_of_exists w P (by simpa using h)

@[simp]
lemma prefixUntil_append_suffixFrom (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.prefixUntil P ++ w.suffixFrom P = w := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [prefixUntil_cons, suffixFrom_cons]
    split_ifs with hu
    · simp
    simpa

lemma IsSuffix.suffixFrom_eq_suffixFrom_of_forall (hP : ∀ u ∈ w₂, P u → u ∈ w₁)
    (hnd : w₂.vertex.Nodup) (h : w₁.IsSuffix w₂) : w₁.suffixFrom P = w₂.suffixFrom P := by
  induction h with
  | nil w =>
    symm
    simp only [mem_nil_iff, suffixFrom_nil, suffixFrom_eq_nil_iff,
      List.mem_dropLast_iff hnd w.vertex_ne_nil] at hP ⊢
    grind
  | concat e x w₁ w₂ h ih =>
    rw [concat_vertex, List.nodup_append] at hnd
    obtain hF | hT := em' (∃ u ∈ w₂, P u)
    · rw [suffixFrom_concat_of_forall w₁ P fun u hu huP ↦ hF ⟨u, h.mem hu, huP⟩,
        suffixFrom_concat_of_forall w₂ P fun u hu huP ↦ hF ⟨u, hu, huP⟩]
    have hP' : ∀ u ∈ w₂, P u → u ∈ w₁ := fun u hu huP ↦
      (mem_concat.mp (hP u (mem_concat.mpr (Or.inl hu)) huP)).elim id
      (hnd.2.2 u hu x (by simp) · |>.elim)
    rw [suffixFrom_concat_of_exists w₁ P (by tauto), suffixFrom_concat_of_exists w₂ P hT]
    exact congr_arg (fun w ↦ w.concat e x) <| ih hP' hnd.1

@[simp]
lemma prefixUntil_last_eq_suffixFrom_first (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntil P).last = (w.suffixFrom P).first := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [prefixUntil_cons, suffixFrom_cons]
    split_ifs with hu
    · simp
    simpa

lemma prefixUntil_dropLast_vertex_append_suffixFrom_vertex (w : WList α β) (P : α → Prop)
    [DecidablePred P] :
    (w.prefixUntil P).vertex.dropLast ++ (w.suffixFrom P).vertex = w.vertex := by
  rw [← append_vertex, prefixUntil_append_suffixFrom]

lemma prefixUntil_vertex_append_suffixFrom_tail_vertex (w : WList α β) (P : α → Prop)
    [DecidablePred P] : (w.prefixUntil P).vertex ++ (w.suffixFrom P).vertex.tail = w.vertex := by
  rw [← append_vertex' (prefixUntil_last_eq_suffixFrom_first w P), prefixUntil_append_suffixFrom]

lemma suffixFrom_vertex_filter_eq_vertex_filter (w : WList α β) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] : (w.suffixFrom P).vertex.filter Q = w.vertex.filter Q ∨
    (w.suffixFrom Q).vertex.filter P = w.vertex.filter P := by
  induction w with | nil u => simp | cons u e w ih => grind

lemma prefixUntilLast_append_suffixFromLast (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.prefixUntilLast P ++ w.suffixFromLast P = w := by
  have hends : (w.prefixUntilLast P).last = (w.suffixFromLast P).first := by
    simp only [prefixUntilLast, suffixFromLast, reverse_last, reverse_first]
    exact (w.reverse.prefixUntil_last_eq_suffixFrom_first P).symm
  rw [← reverse_inj_iff, reverse_append hends, prefixUntilLast, suffixFromLast, reverse_reverse,
    reverse_reverse, prefixUntil_append_suffixFrom]

lemma vertex_suffixFrom (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.suffixFrom P).vertex = w.vertex.drop (min (w.vertex.findIdx P) w.length) := by
  induction w with
  | nil u => simp
  | cons u e w ih => by_cases hPu : P u <;> simp [hPu, ih, findIdx_cons]

lemma suffixFromVertex_cons_of_ne [DecidableEq α] (w : WList α β) (hne : x ≠ y) (e : β) :
    (cons x e w).suffixFromVertex y = w.suffixFromVertex y := by
  simp [suffixFromVertex, hne]

lemma suffixFromVertex_append_right_of_notMem [DecidableEq α] {P Q : WList α β} {uf : α}
    (huf : uf ∉ P) : (P ++ Q).suffixFromVertex uf = Q.suffixFromVertex uf := by
  induction P with
  | nil y => simp [suffixFromVertex, nil_append]
  | cons y e P ih =>
    rw [mem_cons_iff, not_or, ← ne_eq] at huf
    simp only [cons_append, suffixFromVertex, suffixFrom_cons, huf.1.symm, ↓reduceIte]
    exact ih huf.2

lemma suffixFromVertex_cons_or [DecidableEq α] (u e) (w : WList α β) (x) :
    (u = x ∧ (cons u e w).suffixFromVertex x = cons u e w) ∨
    (u ≠ x ∧ (cons u e w).suffixFromVertex x = w.suffixFromVertex x) := by
  obtain rfl | h := eq_or_ne u x <;> simp_all [suffixFromVertex]

@[simp]
lemma suffixFromVertex_of_notMem [DecidableEq α] (w : WList α β) (x : α) (hx : x ∉ w) :
    w.suffixFromVertex x = nil w.last := by
  apply w.suffixFrom_eq_nil_of_forall
  grind

@[simp]
lemma suffixFromVertex_first [DecidableEq α] (hxw : x ∈ w) : (w.suffixFromVertex x).first = x :=
  suffixFrom_prop_first (P := (· = x)) ⟨_, hxw, rfl⟩


lemma suffixFrom_eq_suffixFromVertex_first [DecidableEq α] (h : ∃ u ∈ w, P u) :
    w.suffixFromVertex (w.suffixFrom P).first = w.suffixFrom P := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    obtain hT | hF := em (P u)
    · simp [suffixFromVertex, hT]
    simp only [mem_cons_iff, exists_eq_or_imp, hF, false_or, suffixFrom_cons, ↓reduceIte] at h ⊢
    have hne : u ≠ (w.suffixFrom P).first := fun heq ↦ hF <| heq ▸ (suffixFrom_prop_first h)
    rw [suffixFromVertex_cons_of_ne _ hne]
    exact ih h

lemma suffixFrom_eq_suffixFromVertex_first_of_nodup [DecidableEq α] (hnd : w.vertex.Nodup) :
    w.suffixFromVertex (w.suffixFrom P).first = w.suffixFrom P := by
  induction w with
  | nil u => simp
  | cons u e w ih =>
    obtain hT | hF := em (P u)
    · simp [suffixFromVertex, hT]
    have hne : (w.suffixFrom P).first ≠ u := by
      rintro rfl
      exact (List.nodup_cons.mp hnd).1 ((suffixFrom_isSuffix ..).mem first_mem)
    simp only [suffixFrom_cons, hF, ↓reduceIte]
    rw [suffixFromVertex_cons_of_ne _ hne.symm]
    exact ih (by simpa using (List.nodup_cons.mp hnd).2)

@[simp]
lemma suffixFromVertex_last (w : WList α β) (x) [DecidableEq α] :
    (w.suffixFromVertex x).last = w.last :=
  suffixFrom_last ..

@[simp]
lemma suffixFromVertex_eq_self_iff [DecidableEq α] (w : WList α β) (x : α) :
    w.suffixFromVertex x = w ↔ w.Nil ∨ w.first = x := w.suffixFrom_eq_self_iff (· = x)

@[simp]
lemma prefixUntilVertex_append_suffixFromVertex [DecidableEq α] (w : WList α β) (x : α) :
    w.prefixUntilVertex x ++ w.suffixFromVertex x = w :=
  prefixUntil_append_suffixFrom ..

lemma sufixFromVertex_length [DecidableEq α] (w : WList α β) (x : α) (hx : x ∈ w) :
    (w.suffixFromVertex x).length + w.idxOf x = w.length := by
  induction w with | nil => simp_all [suffixFromVertex] | cons u e w ih =>
  obtain rfl | hu := eq_or_ne x u
  · simp [suffixFromVertex]
  simp_all [idxOf_cons_ne hu.symm ]
  have he : (cons u e w).suffixFromVertex x = w.suffixFromVertex x := by
    simp_all [suffixFromVertex, suffixFrom_cons w]
    intro h
    by_contra
    exact hu h.symm
  rw [he]
  exact Eq.symm ((fun {m k n} ↦ Nat.add_left_inj.mpr) ih.symm)

@[simp]
lemma suffixFromVertex_first_eq [DecidableEq α] (w : WList α β) :
    w.suffixFromVertex w.first = w := by
  induction w <;> simp_all [suffixFromVertex, suffixFrom]

lemma suffixFromVertex_second_eq [DecidableEq α] (e) (hx : x ≠ w.first) :
    (cons x e w).suffixFromVertex w.first = w := by
  simp only [suffixFromVertex, suffixFrom_cons, hx, ↓reduceIte]
  exact suffixFromVertex_first_eq w

lemma prefixUntilVertex_suffixFromVertex_length [DecidableEq α] (w : WList α β) (x : α)
    (hx : x ∈ w) :
    (w.prefixUntilVertex x).length + (w.suffixFromVertex x).length = w.length := by
  rw [prefixUntilVertex_length hx, ←sufixFromVertex_length w x hx, add_comm]

@[simp]
lemma prefixUntilVertex_last_eq_suffixFromVertex_first [DecidableEq α] (hx : x ∈ w) :
    (w.prefixUntilVertex x).last = (w.suffixFromVertex x).first := by
  rw [prefixUntilVertex_last hx, suffixFromVertex_first hx]

@[simp]
lemma suffixFromVertex_idempotent [DecidableEq α] (p : WList α β) (x) :
    (p.suffixFromVertex x).suffixFromVertex x = p.suffixFromVertex x := by
  induction p generalizing x with | nil u => simp_all [suffixFromVertex] | cons x' e p IH =>
  obtain rfl | hne := eq_or_ne x' x <;> simp_all [suffixFromVertex]

@[simp]
lemma prefixUntilLast_isPrefix (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntilLast P).IsPrefix w := by
  rw [← reverse_isSuffix_reverse_iff, prefixUntilLast, reverse_reverse]
  apply suffixFrom_isSuffix

-- @[simp, grind .]
lemma prefixUntilLast_prop_last_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    P (w.prefixUntilLast P).last ↔ ∃ x ∈ w, P x := by
  rw [prefixUntilLast, reverse_last]
  exact (w.reverse.suffixFrom_prop_first_iff ..).trans <| by simp

lemma prefixUntilLast_prop_last (h : ∃ x ∈ w, P x) : P (w.prefixUntilLast P).last :=
  prefixUntilLast_prop_last_iff .. |>.mpr h

@[simp]
lemma prefixUntilLast_first (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.prefixUntilLast P).first = w.first := by
  rw [prefixUntilLast, reverse_first, suffixFrom_last, reverse_last]

lemma prefixUntilLast_vertex_filter_eq_vertex_filter (w : WList α β) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] : (w.prefixUntilLast P).vertex.filter Q = w.vertex.filter Q
    ∨ (w.prefixUntilLast Q).vertex.filter P = w.vertex.filter P := by
  simp only [prefixUntilLast, reverse_vertex, List.filter_reverse]
  rcases suffixFrom_vertex_filter_eq_vertex_filter w.reverse P Q with h | h
  · exact Or.inl (by rw [h, reverse_vertex, filter_reverse, List.reverse_reverse])
  · exact Or.inr (by rw [h, reverse_vertex, filter_reverse, List.reverse_reverse])

/-- `w.prefixUntil P` is a prefix of `w.prefixUntilLast P` if `P` occurs in `w`.
  Otherwise, `w.prefixUntil P = w` and `w.prefixUntilLast P = nil w.first`. -/
@[simp]
lemma prefixUntil_isPrefix_prefixUntilLast (w : WList α β) (P : α → Prop) [DecidablePred P]
    (h : ∃ x ∈ w, P x) : (w.prefixUntil P).IsPrefix (w.prefixUntilLast P) := by
  match w with
  | nil x => simp
  | cons x e w =>
    by_cases hP : P x
    · simp [prefixUntil_cons, hP]
    have h' : ¬(∀ u ∈ w, ¬ P u) := by simpa [hP] using h
    simp only [prefixUntil_cons, hP, ↓reduceIte, prefixUntilLast, reverse_cons, suffixFrom_concat,
      reverse_vertex, decide_not, all_reverse, all_eq_true, mem_vertex, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, h', concat_reverse]
    exact (prefixUntil_isPrefix_prefixUntilLast w P (by simpa using h')).cons x e

-- lemma prefixUntilLast_eq_prefixUntil (w : WList α β) (P : α → Prop) [DecidablePred P]
--     (h : w.vertex.countP P = 1) : w.prefixUntilLast P = w.prefixUntil P := by sorry

lemma prefixUntilLast_eq_prefixUntil_of_nodup [DecidableEq α] (hnd : w.vertex.Nodup)
    (h : w.vertex.count x = 1) : w.prefixUntilLast (· = x) = w.prefixUntilVertex x := by
  rw [List.count_eq_length_filter, length_eq_one_iff] at h
  obtain ⟨y, hy⟩ := h
  have hwl := w.prefixUntilLast_isPrefix (· = x)
  have hin : ∀ z, z ∈ w.vertex.filter (· == x) ↔ z = y := by simp [hy]
  simp only [mem_filter, mem_vertex, beq_iff_eq] at hin
  have hex : ∃ z ∈ w, z = x := ⟨y, hin y |>.mpr rfl⟩
  refine (prefixUntil_isPrefix_prefixUntilLast w (· = x) hex).eq_of_last_mem
    (hnd.sublist hwl.prefix.sublist) ?_ |>.symm
  obtain rfl := (hin _).mp ⟨hwl.subset last_mem, (w.prefixUntilLast_prop_last hex)⟩
  exact ((hin _).mp ⟨(w.prefixUntil_isPrefix (· = x)).subset last_mem,
    (w.prefixUntil_prop_last hex)⟩) ▸ last_mem

@[simp]
lemma suffixFromLast_isSuffix (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.suffixFromLast P).IsSuffix w := by
  rw [← reverse_isPrefix_reverse_iff, suffixFromLast, reverse_reverse]
  apply prefixUntil_isPrefix

lemma suffixFromLast_prop_first_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    P (w.suffixFromLast P).first ↔ ∃ x ∈ w, P x := by
  rw [suffixFromLast, reverse_first]
  exact (w.reverse.prefixUntil_prop_last_iff ..).trans <| by simp

lemma suffixFromLast_prop_first (h : ∃ x ∈ w, P x) : P (w.suffixFromLast P).first :=
  suffixFromLast_prop_first_iff .. |>.mpr h

@[simp]
lemma suffixFromLast_last (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.suffixFromLast P).last = w.last := by
  rw [suffixFromLast, reverse_last, prefixUntil_first, reverse_first]

lemma suffixFromLast_first_eq_of_prop (hv : v ∈ w.suffixFromLast P) (hvP : P v) :
    (w.suffixFromLast P).first = v := by
  rw [suffixFromLast, reverse_first, prefixUntil_last_eq_of_prop ?_ hvP]
  unfold suffixFromLast at hv
  rwa [mem_reverse] at hv

lemma suffixFromLast_first_eq_iff_prop (h : ∃ x ∈ w, P x) :
    P v ∧ v ∈ w.suffixFromLast P ↔ (w.suffixFromLast P).first = v := by
  refine ⟨fun ⟨hvP, hv⟩ ↦ suffixFromLast_first_eq_of_prop hv hvP, ?_⟩
  rintro rfl
  exact ⟨suffixFromLast_prop_first h, first_mem⟩

lemma suffixFromLast_not_prop (hx : x ∈ w.suffixFromLast P)
    (hne : (w.suffixFromLast P).first ≠ x) : ¬ P x := by
  rw [suffixFromLast, mem_reverse] at hx
  rw [suffixFromLast, reverse_first] at hne
  exact prefixUntil_not_prop hx hne

lemma suffixFromLast_inter_eq_first [DecidablePred (· ∈ S)] (h : ∃ u ∈ w, u ∈ S) :
    S ∩ V(w.suffixFromLast (· ∈ S)) = {(w.suffixFromLast (· ∈ S)).first} := by
  ext x
  simp only [mem_inter_iff, mem_vertexSet_iff, mem_singleton_iff]
  rw [eq_comm, suffixFromLast_first_eq_iff_prop h]

@[simp]
lemma suffixFromLast_eq_self_iff (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.suffixFromLast P = w ↔ ∀ x ∈ w.vertex.tail, ¬ P x := by
  rw [suffixFromLast, WList.reverse_eq_comm, w.reverse.prefixUntil_eq_self_iff P]
  simp

lemma suffixFromLast_eq_self_of_forall (h : ∀ x ∈ w, ¬ P x) : w.suffixFromLast P = w := by
  rw [suffixFromLast, w.reverse.prefixUntil_eq_self_of_forall (by simpa), reverse_reverse]

lemma IsSuffix.suffixFromLast_eq_suffixFromLast_of_exists (hw' : w'.IsSuffix w)
    (h : ∃ u ∈ w', P u) : w'.suffixFromLast P = w.suffixFromLast P := by
  rw [suffixFromLast, suffixFromLast,
    hw'.reverse_isPrefix_reverse.prefixUntil_eq_prefixUntil_of_exists]
  simpa using h

lemma IsPrefix.prefixUntilLast_eq_prefixUntilLast_of_forall (hP : ∀ u ∈ w₂, P u → u ∈ w₁)
    (hnd : w₂.vertex.Nodup) (h : w₁.IsPrefix w₂) : w₁.prefixUntilLast P = w₂.prefixUntilLast P := by
  rw [prefixUntilLast, prefixUntilLast, ← reverse_inj_iff, reverse_reverse, reverse_reverse]
  refine h.reverse_isSuffix_reverse.suffixFrom_eq_suffixFrom_of_forall ?_ ?_
  · exact fun u hu ↦ by simpa using hP u (by simpa using hu)
  simpa [reverse_vertex] using (List.nodup_reverse.mpr hnd)

@[simp]
lemma suffixFrom_isSuffix_suffixFromLast {w : WList α β} (h : ∃ x ∈ w, P x) :
    (w.suffixFromLast P).IsSuffix (w.suffixFrom P) := by
  match w with
  | nil x => simp [suffixFromLast]
  | cons x e w =>
    simp only [suffixFrom_cons, suffixFromLast, reverse_cons, prefixUntil_concat, reverse_vertex,
      decide_not, all_reverse, all_eq_true, mem_vertex, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not]
    split_ifs with hPx hPw hPw
    · simp
    · absurd h
      simpa [hPw]
    · exact (w.suffixFromLast_isSuffix P).cons x e
    simp only [mem_cons_iff, exists_eq_or_imp, hPw, false_or] at h
    exact suffixFrom_isSuffix_suffixFromLast h

lemma suffixFrom_eq_suffixFromLast_of_nodup [DecidableEq α] (hnd : w.vertex.Nodup)
    (h : w.vertex.count x = 1) : w.suffixFrom (· = x) = w.suffixFromLast (· = x) := by
  rw [← w.reverse_reverse] at h ⊢
  rw [← reverse_inj_iff]
  rw [reverse_vertex, List.count_reverse] at h
  change (w.reverse.prefixUntilLast (· = x)) =
    (w.reverse.reverse.reverse.prefixUntil (· = x)).reverse.reverse
  simp only [reverse_reverse]
  rw [← List.nodup_reverse, ← reverse_vertex] at hnd
  exact prefixUntilLast_eq_prefixUntil_of_nodup hnd h

lemma suffixFromLast_vertex_tail_not_prop (hx : x ∈ (w.suffixFromLast P).vertex.tail) : ¬ P x := by
  simp only [suffixFromLast, reverse_vertex, tail_reverse, List.mem_reverse] at hx
  exact prefixUntil_vertex_dropLast_not_prop hx

end vertex

section edge

variable {Q : β → Prop} [DecidablePred Q]

lemma prefixUntilEdge_isPrefix_dropLast {w : WList α β} (hQ : ∃ e ∈ E(w), Q e) :
    (w.prefixUntilEdge Q).IsPrefix w.dropLast := by
  match w with
  | .nil u => simp
  | .cons u e (nil v) =>
    simp only [cons_edgeSet, nil_edgeSet, insert_empty_eq, mem_singleton_iff, exists_eq_left] at hQ
    simp [hQ]
  | .cons u e (cons v f w) => _
  have hQ' : Q e ∨ ∃ e_1 ∈ E(cons v f w), Q e_1 := by simp_all
  by_cases hQe : Q e
  · simp [hQe]
  simp only [hQe, not_false_eq_true, prefixUntilEdge_cons_false, dropLast_cons_cons]
  exact (prefixUntilEdge_isPrefix_dropLast (hQ'.resolve_left hQe)).cons ..

lemma prefixUntilEdge_vertex_isPrefix_dropLast {w : WList α β} (hQ : ∃ e ∈ E(w), Q e) :
    (w.prefixUntilEdge Q).vertex <+ w.vertex.dropLast := by
  match w with
  | .nil u => simp at hQ
  | .cons u e (nil v) =>
    simp only [cons_edgeSet, nil_edgeSet, insert_empty_eq, mem_singleton_iff, exists_eq_left] at hQ
    simp [hQ]
  | .cons u e (cons v f w) => _
  have hQ' : Q e ∨ ∃ e_1 ∈ E(cons v f w), Q e_1 := by simp_all
  by_cases hQe : Q e
  · simp [hQe]
  simp only [hQe, not_false_eq_true, prefixUntilEdge_cons_false, cons_vertex,
    List.dropLast_cons_cons, cons_sublist_cons]
  exact prefixUntilEdge_vertex_isPrefix_dropLast (hQ'.resolve_left hQe)

lemma suffixFromEdge_isSuffix_tail {w : WList α β} (hQ : ∃ e ∈ E(w), Q e) :
    (w.suffixFromEdge Q).IsSuffix w.tail := by
  match w with
  | .nil u => simp at hQ
  | .cons u e w =>
    by_cases hQe : Q e
    · simp [hQe]
    simp only [hQe, not_false_eq_true, suffixFromEdge_cons_false, tail_cons]
    exact suffixFromEdge_isSuffix w Q

lemma suffixFromEdge_vertex_isSuffix_tail {w : WList α β} (hQ : ∃ e ∈ E(w), Q e) :
    (w.suffixFromEdge Q).vertex <:+ w.vertex.tail := by
  match w with
  | .nil u => simp at hQ
  | .cons u e w => simpa using (suffixFromEdge_isSuffix_tail hQ).suffix

lemma prefixUntilEdgeLabel_edge_notMem [DecidableEq β] :
    e ∉ (w.prefixUntilEdgeLabel e).edge := by
  induction w with
  | nil u => simp [prefixUntilEdgeLabel]
  | cons u f w ih =>
    obtain rfl | hf := eq_or_ne e f
    · simp [prefixUntilEdgeLabel, prefixUntilEdge]
    simpa only [prefixUntilEdgeLabel, prefixUntilEdge, hf.symm, ↓reduceIte, cons_edge, mem_cons, hf,
      false_or]

lemma prefixUntilEdgeLabel_append_cons_suffixFromEdgeLabel [DecidableEq β] (he : e ∈ w.edge) :
    w.prefixUntilEdgeLabel e ++ cons (w.prefixUntilEdgeLabel e).last e
      (w.suffixFromEdgeLabel e) = w := by
  induction w with
  | nil u => simp at he
  | cons u f w ih =>
    obtain rfl | hef := eq_or_ne e f
    · simp [prefixUntilEdgeLabel, suffixFromEdgeLabel]
    simp only [prefixUntilEdgeLabel, suffixFromEdgeLabel, cons_edge, mem_cons, hef,
      false_or] at ih he ⊢
    simpa only [hef.symm, not_false_eq_true, prefixUntilEdge_cons_false, last_cons,
      suffixFromEdge_cons_false, cons_append, cons.injEq, true_and] using ih he

lemma suffixFromEdgeLabel_edge_notMem [DecidableEq β] (hnd : w.edge.Nodup) :
    e ∉ (w.suffixFromEdgeLabel e).edge := by
  obtain hF | hT := em' (e ∈ w.edge)
  · exact mt (w.suffixFromEdge_isSuffix (· = e) |>.edge_subset ·) hF
  have hre := prefixUntilEdgeLabel_append_cons_suffixFromEdgeLabel hT
  rw [← hre, append_edge, cons_edge, List.nodup_append, List.nodup_cons] at hnd
  exact hnd.2.1.1

lemma isLink_prefixUntilEdgeLabel_suffixFromEdgeLabel [DecidableEq β] (he : e ∈ w.edge) :
    w.IsLink e (w.prefixUntilEdgeLabel e).last (w.suffixFromEdgeLabel e).first := by
  induction w with
  | nil u => simp at he
  | cons u f w ih =>
    obtain rfl | hf := eq_or_ne e f
    · have h := IsLink.cons_left u e w
      simpa [prefixUntilEdgeLabel, suffixFromEdgeLabel, prefixUntilEdge, suffixFromEdge,
        ↓reduceIte] using h
    simp only [cons_edge, mem_cons, hf, false_or, prefixUntilEdgeLabel, prefixUntilEdge, hf.symm,
    ↓reduceIte, last_cons, suffixFromEdgeLabel, suffixFromEdge] at he ⊢
    exact (ih he).cons u f

end edge

lemma IsSublist.exists_append_append (hw₀ : w₀.IsSublist w) (hw : w.vertex.Nodup) :
    ∃ w₁ w₂, w₁.last = w₀.first ∧ w₀.last = w₂.first ∧ w = w₁ ++ w₀ ++ w₂ := by
  classical
  induction hw₀ with
  | @nil x w h =>
    refine ⟨w.prefixUntilVertex x, w.suffixFromVertex x, ?_⟩
    rw [nil_first, nil_last, prefixUntilVertex_last h, suffixFromVertex_first h,
      append_assoc, nil_append, prefixUntilVertex_append_suffixFromVertex]
    simp
  | @cons x e w₁ w₂ h ih =>
    simp only [cons_vertex, nodup_cons, mem_vertex] at hw
    obtain ⟨w₁', w₂', h_eq, h_eq', rfl⟩ := ih hw.2
    exact ⟨WList.cons x e w₁', w₂', by simp [h_eq', h_eq]⟩
  | @cons₂ x e w₁ w₂ h h_eq ih =>
    simp only [cons_vertex, nodup_cons, mem_vertex] at hw
    obtain ⟨w₁', w₂', h1, h2, rfl⟩ := ih hw.2
    cases w₁' with
    | nil u => exact ⟨WList.nil x, w₂', by simpa⟩
    | cons u e w₁' =>
    exfalso
    obtain rfl : w₁.first = u := by simpa using h_eq
    rw [cons_append, append_vertex' (by simpa)] at hw
    simp at hw

/-- If `w₀` is a sublist `w` and `w` has no vertex repetitions,
then `w₀` is a suffix of a prefix of `w`. -/
lemma IsSublist.exists_isPrefix_isSuffix (hw₀ : w₀.IsSublist w) (hw : w.vertex.Nodup) :
    ∃ w', w'.IsPrefix w ∧ w₀.IsSuffix w' := by
  obtain ⟨w₁, w₂, h1, h2, rfl⟩ := hw₀.exists_append_append hw
  exact ⟨w₁ ++ w₀, isPrefix_append_right (by simpa), isSuffix_append_left ..⟩

lemma isSublist_iff_isInfix (hnd : w.vertex.Nodup) : w₀ ≤ w ↔ w₀.IsInfix w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isSublist⟩
  obtain ⟨wL, wR, hL, hR, rfl⟩ := h.exists_append_append hnd
  exact ⟨wL, wR, hL, hR, rfl⟩

lemma exists_sublist_of_mem_mem (hx : x ∈ w) (hy : y ∈ w) : ∃ w₀ : WList α β,
    w₀.IsSublist w ∧ (x = w₀.first ∧ y = w₀.last ∨ x = w₀.last ∧ y = w₀.first) := by
  classical
  let w₁ := w.prefixUntilVertex x
  let w₂ := w.suffixFromVertex x
  have h : w₁ ++ w₂ = w := w.prefixUntilVertex_append_suffixFromVertex x
  by_cases hyw₁ : y ∈ w₁
  · use w₁.suffixFromVertex y, (w₁.suffixFromVertex_isSuffix y).isSublist.trans
      (w.prefixUntilVertex_isPrefix x).isSublist, .inr ⟨?_, ?_⟩
    · simp only [suffixFromVertex_last, w₁]
      exact (prefixUntilVertex_last hx).symm
    · simp only [w₁]
      exact (suffixFromVertex_first hyw₁).symm
  have hyw₂ : y ∈ w₂ := by
    rw [← h, ← mem_vertex, append_vertex] at hy
    have hw₁dl : y ∉ w₁.vertex.dropLast := (hyw₁ <| w₁.vertex.dropLast_sublist.mem ·)
    simpa [mem_append, hw₁dl, mem_vertex, false_or] using hy
  use w₂.prefixUntilVertex y, (w₂.prefixUntilVertex_isPrefix y).isSublist.trans
    (w.suffixFromVertex_isSuffix x).isSublist, .inl ⟨?_, ?_⟩
  · simp only [prefixUntilVertex_first, w₂]
    exact (suffixFromVertex_first hx).symm
  · exact (prefixUntilVertex_last hyw₂).symm

end WList

end

/-! ## Decomposition at sets and predicates -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β}

namespace WList

/- This is a subwalk of `w` from the vertex in `S` to the vertex in `T` with all intermediate
  vertices not in `S` or `T`, if such subwalk exists. Otherwise, it starts/ends at the boundary of
  the given walk. If there are multiple such subwalks, it returns the last one.
  In the case where `w` is a path with some vertex in `S` before some vertex in `T`,
  its result satisfies `w.IsPathFrom S T`. -/
def betweenSets (w : WList α β) (S T : Set α) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] :
    WList α β := (w.suffixFromLast (· ∈ S)).prefixUntil (· ∈ T)

variable {S T : Set α} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]

@[simp]
lemma betweenSets_isInfix (w : WList α β) (S T : Set α) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : (w.betweenSets S T).IsInfix w :=
  (prefixUntil_isPrefix _ _).isInfix.trans (w.suffixFromLast_isSuffix (· ∈ S)).isInfix

@[grind =]
lemma betweenSets_first_mem_iff (w : WList α β) (S T : Set α) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : (w.betweenSets S T).first ∈ S ↔ ∃ x ∈ w, x ∈ S := by
  rw [betweenSets, prefixUntil_first]
  exact suffixFromLast_prop_first_iff ..

lemma betweenSets_first_mem (hw : ∃ x ∈ w, x ∈ S) : (w.betweenSets S T).first ∈ S := by
  rw [betweenSets, prefixUntil_first]
  exact suffixFromLast_prop_first hw

lemma betweenSets_first_eq_of_mem  (hv : v ∈ w.betweenSets S T) (hvS : v ∈ S) :
    (w.betweenSets S T).first = v := by
  rw [betweenSets, prefixUntil_first]
  exact suffixFromLast_first_eq_of_prop ((prefixUntil_isPrefix _ _).mem hv) hvS

lemma betweenSets_first_eq_iff_mem (hw : ∃ x ∈ w, x ∈ S) :
    (w.betweenSets S T).first = v ↔ v ∈ V(w.betweenSets S T) ∧ v ∈ S :=
  ⟨fun h ↦ ⟨h ▸ first_mem, h ▸ betweenSets_first_mem hw⟩,
    fun ⟨hv, hvS⟩ ↦ betweenSets_first_eq_of_mem hv hvS⟩

lemma betweenSets_vertex_tail_not_prop (w : WList α β) (S T : Set α) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : ∀ x ∈ (w.betweenSets S T).vertex.tail, x ∉ S := by
  intro x hx
  have := (w.suffixFromLast (· ∈ S)).prefixUntil_isPrefix (· ∈ T) |>.prefix.tail
  exact suffixFromLast_vertex_tail_not_prop (this.mem hx)

/- When there are multiple `S` to `T` segments in `w`, `w.betweenSets S T` will return the
  last such segment. This is an arbitrary choice and it means that `betweenSets_first_mem`
  only requires having some vertex from `S` in `w`, whereas for this lemma, it is more strict. -/
lemma betweenSets_last_mem (hw : ∃ u ∈ w.suffixFromLast (· ∈ S), u ∈ T) :
    (w.betweenSets S T).last ∈ T := by
  rw [betweenSets]
  exact prefixUntil_prop_last hw

lemma betweenSets_last_eq_of_mem (hv : v ∈ w.betweenSets S T) (hvT : v ∈ T) :
    (w.betweenSets S T).last = v :=
  prefixUntil_last_eq_of_prop hv hvT

lemma betweenSets_last_eq_iff_mem (hw : ∃ u ∈ w.suffixFromLast (· ∈ S), u ∈ T) :
    (w.betweenSets S T).last = v ↔ v ∈ V(w.betweenSets S T) ∧ v ∈ T :=
  ⟨fun h ↦ ⟨h ▸ last_mem, h ▸ betweenSets_last_mem hw⟩,
    fun ⟨hv, hvT⟩ ↦ betweenSets_last_eq_of_mem hv hvT⟩

lemma betweenSets_vertex_dropLast_not_prop (w : WList α β) (S T : Set α) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : ∀ x ∈ (w.betweenSets S T).vertex.dropLast, x ∉ T :=
  fun _ ↦ prefixUntil_vertex_dropLast_not_prop

lemma betweenSets_isPrefix_iff (S T : Set α) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (hnd : w.vertex.Nodup) : (w.betweenSets S T).IsPrefix w ↔ ∀ x ∈ w.vertex.tail, x ∉ S := by
  rw [← suffixFromLast_eq_self_iff w (· ∈ S)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (w.suffixFromLast_isSuffix (· ∈ S)).eq_of_first_mem hnd ?_
    have hf : (w.suffixFromLast (· ∈ S)).first = w.first := by simpa [betweenSets] using h.first_eq
    exact hf ▸ first_mem
  rw [betweenSets, h]
  exact prefixUntil_isPrefix ..

def breakAt_aux (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β)
    (L : List (WList α β)) : List (WList α β) :=
  match w with
  | nil x => if P x then nil x :: (cons x e' w') :: L else (cons x e' w') :: L
  | cons x e w => if P x
    then breakAt_aux w P e (nil x) ((cons x e' w') :: L)
    else breakAt_aux w P e (cons x e' w') L

@[simp]
lemma breakAt_aux_length (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β)
    (L : List (WList α β)) :
    (breakAt_aux w P e' w' L).length = w.vertex.countP P + L.length + 1 := by
  match w with
  | nil x => by_cases hPx : P x <;> unfold breakAt_aux <;> simp [hPx, add_comm]
  | cons x e w =>
    by_cases hPx : P x <;> unfold breakAt_aux <;> simp only [hPx, ↓reduceIte, cons_vertex,
      decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, countP_cons_of_pos,
      countP_cons_of_neg] <;> rw [breakAt_aux_length]
    simp only [length_cons, Nat.add_right_cancel_iff]
    omega

lemma breakAt_aux_append (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β)
    (L : List (WList α β)) :
    (breakAt_aux w P e' w' L) = breakAt_aux w P e' w' [] ++ L := by
  match w with
  | nil x => by_cases hPx : P x <;> unfold breakAt_aux <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> unfold breakAt_aux
    · simp only [hPx, ↓reduceIte]
      rw [breakAt_aux_append, breakAt_aux_append w P (L := [cons x e' w'])]
      simp
    simp only [hPx, ↓reduceIte]
    rw [breakAt_aux_append]

lemma breakAt_aux_eq_concat (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β)
    (w' w'' : WList α β) :
    (breakAt_aux w P e' w' [w'']) = (breakAt_aux w P e' w' []).concat w'' := by
  rw [breakAt_aux_append, concat_eq_append]

@[simp]
lemma breakAt_aux_foldl (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β):
    (breakAt_aux w P e' w' []).foldl (· ++ ·) (nil x) = w.reverse.concat e' w'.first ++ w' := by
  match w with
  | nil x => by_cases hPx : P x <;> unfold breakAt_aux <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> unfold breakAt_aux <;> simp only [hPx, ↓reduceIte, reverse_cons] <;>
    rw [breakAt_aux_append, List.foldl_append, breakAt_aux_foldl] <;> simp

lemma breakAt_aux_ne_nil' (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β)
    (w' : WList α β) : (breakAt_aux w P e' w' []) ≠ [] := by
  match w with
  | nil x => by_cases hPx : P x <;> unfold breakAt_aux <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> unfold breakAt_aux <;> simp only [hPx, ↓reduceIte]
    · rw [breakAt_aux_append]
      simp
    exact breakAt_aux_ne_nil' w P e (cons x e' w')

@[simp]
lemma breakAt_aux_ne_nil (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β)
    (L : List (WList α β)) : (breakAt_aux w P e' w' L) ≠ [] := by
  rw [breakAt_aux_append]
  simp [breakAt_aux_ne_nil']

lemma breakAt_aux_getLast (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β)
    (w' : WList α β) : (breakAt_aux w P e' w' []).getLast (by simp) =
    (w.prefixUntil P).reverse ++ cons w.first e' w' := by
  match w with
  | nil u => by_cases hPu : P u <;> unfold breakAt_aux <;> simp [hPu]
  | cons u e w =>
    by_cases hPu : P u <;> unfold breakAt_aux <;> simp only [hPu, ↓reduceIte, prefixUntil_cons,
      reverse_nil, first_cons, nil_append]
    · suffices (w.breakAt_aux P e (nil u) [] ++ [cons u e' w']).getLast (by simp) = cons u e' w' by
        convert this using 2
        rw [breakAt_aux_append]
      simp
    rw [breakAt_aux_getLast]
    simp

lemma breakAt_aux_head (w : WList α β) (P : α → Prop) [DecidablePred P] (e' : β) (w' : WList α β) :
    (breakAt_aux w P e' w' []).head (by simp) = if w.vertex.all (¬ P ·)
    then (w.suffixFromLast P).reverse ++ cons w.first e' w' else (w.suffixFromLast P).reverse := by
  match w with
  | nil x => by_cases hPx : P x <;> unfold breakAt_aux suffixFromLast <;> simp [hPx]
  | cons x e w =>
    unfold breakAt_aux suffixFromLast
    have h : (w.breakAt_aux P e (nil x) [cons x e' w']).head (by simp) =
      if (w.vertex.all fun x ↦ decide ¬P x)
      then (w.suffixFromLast P).reverse ++ cons w.first e (nil x)
      else (w.suffixFromLast P).reverse := by
      simp only [← breakAt_aux_head, breakAt_aux_append w P e (nil x) [cons x e' w'],
        ne_eq, breakAt_aux_ne_nil, not_false_eq_true, head_append_of_ne_nil]
    by_cases hPx : P x <;> by_cases hPw : w.vertex.all fun x ↦ !decide (P x) <;> simp [hPx, hPw, h]
    · simp only [suffixFromLast, reverse_reverse, prefixUntil_concat, reverse_vertex, decide_not,
      all_reverse, hPw, ↓reduceIte]
      rw [WList.concat_eq_append, prefixUntil_eq_self_of_forall (by simpa using hPw)]
      simp
    · simp [suffixFromLast, prefixUntil_concat, hPw]
    · rw [breakAt_aux_head]
      simp only [decide_not, hPw, ↓reduceIte, suffixFromLast, reverse_reverse, prefixUntil_concat,
        reverse_vertex, all_reverse, WList.concat_append, reverse_last]
      rw [prefixUntil_eq_self_of_forall (by simpa using hPw)]
    rw [breakAt_aux_head]
    simp [hPw, suffixFromLast, prefixUntil_concat]

lemma breakAt_aux_isChain_eq (w : WList α β) (P : α → Prop) [DecidablePred P] {e' : β}
    {w' : WList α β} : (w.breakAt_aux P e' w' []).IsChain (·.last = ·.first) := by
  unfold breakAt_aux
  match w with
  | nil u => by_cases hPu : P u <;> simp [hPu]
  | cons u e w =>
    by_cases hPu : P u <;> simp only [hPu, ↓reduceIte]
    · rw [breakAt_aux_append, List.isChain_append]
      simp only [breakAt_aux_isChain_eq, Option.mem_def, head?_cons,
        Option.some.injEq, forall_eq', first_cons, true_and]
      rw [getLast?_eq_getLast_of_ne_nil (by simp)]
      simp [breakAt_aux_getLast]
    exact w.breakAt_aux_isChain_eq P

lemma nonempty_of_mem_breakAt_aux_tail (w : WList α β) (P : α → Prop) [DecidablePred P] {e' : β}
    {w' Q : WList α β} (hQ : Q ∈ (w.breakAt_aux P e' w' []).tail) : Q.Nonempty := by
  unfold breakAt_aux at hQ
  match w with
  | nil x => by_cases hPx : P x <;> simp_all
  | cons x e w =>
    by_cases hPx : P x <;> simp_all only [↓reduceIte]
    · rw [breakAt_aux_append] at hQ
      obtain hQ | rfl : Q ∈ (w.breakAt_aux P e (nil x) []).tail ∨ Q = cons x e' w' := by
        simpa using hQ
      · exact w.nonempty_of_mem_breakAt_aux_tail P hQ
      simp
    exact w.nonempty_of_mem_breakAt_aux_tail P hQ

lemma breakAt_aux_map_first_eq_vertex_filter (w : WList α β) (P : α → Prop) [DecidablePred P]
    {e' : β} {w' : WList α β} :
    (w.breakAt_aux P e' w' []).tail.map (·.first) = (w.vertex.filter P).reverse := by
  unfold breakAt_aux
  match w with
  | nil x => by_cases hPx : P x <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> simp [hPx, ↓reduceIte, -List.map_tail]
    · rw [breakAt_aux_append]
      simp only [List.map_append, List.map_cons, first_cons, List.map_nil, ne_eq,
        breakAt_aux_ne_nil, not_false_eq_true, tail_append_of_ne_nil]
      rw [w.breakAt_aux_map_first_eq_vertex_filter P]
    rw [breakAt_aux_map_first_eq_vertex_filter]

/-- The segmentation of `w` breaks `w` at every vertex satisfying `P` and returns
  the list of segments. With the possible exception of the first and the last segment,
  all segments have the endpoints satisfying `P`.
  If `P` never occurs, this is `[w]`.
  If `w.first` satisfies `P`, then the first segment is `nil w.first`.
  Similarly, if `w.last` satisfies `P`, then the last segment is `nil w.last`. -/
def breakAt (w : WList α β) (P : α → Prop) [DecidablePred P] : List (WList α β) :=
  match w.reverse with
  | nil x => if P x then [nil x, nil x] else [nil x]
  | cons x e w => if P x
    then breakAt_aux w P e (nil x) [nil x]
    else breakAt_aux w P e (nil x) []

variable {P : α → Prop} [DecidablePred P]

@[simp]
lemma breakAt_nil : (nil x (β := β)).breakAt P = if P x then [nil x, nil x] else [nil x] := rfl

lemma breakAt_reverse_ne_nil (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.reverse.breakAt P ≠ [] := by
  match w with
  | nil u => by_cases hPu : P u <;> simp [hPu]
  | cons u e w => by_cases hPu : P u <;> simp [breakAt, hPu]

@[simp]
lemma breakAt_ne_nil : w.breakAt P ≠ [] := by
  rw [← w.reverse_reverse]
  apply breakAt_reverse_ne_nil

lemma breakAt_reverse_length (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.reverse.breakAt P).length = w.vertex.countP P + 1 := by
  match w with
  | nil x => by_cases hPx : P x <;> simp [hPx]
  | cons x e w => by_cases hPx : P x <;> simp [breakAt, hPx, breakAt_aux_length]

@[simp]
lemma breakAt_length (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).length = w.vertex.countP P + 1 := by
  conv_lhs => rw [← w.reverse_reverse]
  rw [breakAt_reverse_length]
  simp

lemma breakAt_reverse_foldl_append_cancel (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.reverse.breakAt P).foldl (· ++ ·) (nil x) = w.reverse := by
  unfold breakAt
  rw [reverse_reverse]
  match w with
  | nil u => by_cases hPu : P u <;> simp [hPu]
  | cons u e w =>
    by_cases hPu : P u <;> simp only [hPu, ↓reduceIte, breakAt_aux_foldl, nil_first, concat_last,
      append_nil, reverse_cons]
    rw [breakAt_aux_append, List.foldl_append, breakAt_aux_foldl]
    simp

@[simp]
lemma breakAt_foldl_append_cancel (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).foldl (· ++ ·) (nil x) = w := by
  rw [← w.reverse_reverse, breakAt_reverse_foldl_append_cancel]

@[simp]
lemma breakAt_appendList [Inhabited α] (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P)⁺ = w := breakAt_foldl_append_cancel w P

lemma breakAt_reverse_getLast (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.reverse.breakAt P).getLast (by simp) = (w.prefixUntil P).reverse := by
  unfold breakAt
  match w with
  | nil u => by_cases hPu : P u <;> simp [hPu, prefixUntil]
  | cons u e w =>
    by_cases hPu : P u <;> simp only [reverse_cons, concat_reverse, reverse_reverse, hPu,
      ↓reduceIte, prefixUntil]
    · suffices (w.breakAt_aux P e (nil u) [] ++ [nil u]).getLast (by simp) = nil u by
        convert this using 2
        · rw [breakAt_aux_append]
        rfl
      simp
    rw [breakAt_aux_getLast, WList.concat_eq_append]
    simp

lemma breakAt_getLast (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).getLast (by simp) = w.suffixFromLast P := by
  rw [← w.reverse_reverse, breakAt_reverse_getLast, reverse_reverse]
  rfl

lemma breakAt_reverse_head (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.reverse.breakAt P).head (by simp) = (w.suffixFromLast P).reverse := by
  unfold breakAt
  match w with
  | nil u => by_cases hPu : P u <;> simp [hPu, suffixFromLast]
  | cons u e w =>
    by_cases hPu : P u <;> simp only [reverse_cons, concat_reverse, reverse_reverse, hPu,
      ↓reduceIte, suffixFromLast]
    · suffices (w.breakAt_aux P e (nil u) [] ++ [nil u]).head (by simp) =
        (w.reverse.concat e u).prefixUntil P by
        convert this using 2
        rw [breakAt_aux_append]
      simp only [ne_eq, breakAt_aux_ne_nil, not_false_eq_true, head_append_of_ne_nil,
        breakAt_aux_head, decide_not, suffixFromLast, reverse_reverse]
      by_cases hPw : w.vertex.all fun x ↦ !decide (P x) <;> simp [hPw, prefixUntil_concat]
      simp [w.reverse.prefixUntil_eq_self_of_forall (by simpa [mem_reverse] using hPw),
        WList.concat_eq_append]
    simp only [breakAt_aux_head, decide_not, suffixFromLast, reverse_reverse]
    by_cases hPw : w.vertex.all fun x ↦ !decide (P x) <;> simp [hPw, prefixUntil_concat]
    simp [WList.concat_eq_append, w.reverse.prefixUntil_eq_self_of_forall (by simpa using hPw)]

@[simp]
lemma breakAt_head (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).head (by simp) = w.prefixUntil P := by
  rw [← w.reverse_reverse, breakAt_reverse_head, suffixFromLast, reverse_reverse]

lemma breakAt_reverse_isChain_eq (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.reverse.breakAt P).IsChain (·.last = ·.first) := by
  simp only [breakAt, reverse_reverse]
  match w with
  | nil x => by_cases hPx : P x <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> simp only [hPx, ↓reduceIte]
    · rw [breakAt_aux_append, List.isChain_append]
      simp only [breakAt_aux_isChain_eq, Option.mem_def, head?_cons,
        Option.some.injEq, forall_eq', nil_first, true_and]
      rw [getLast?_eq_getLast_of_ne_nil (by simp)]
      simp [breakAt_aux_getLast]
    exact breakAt_aux_isChain_eq w P

lemma breakAt_isChain_eq (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).IsChain (·.last = ·.first) := by
  rw [← w.reverse_reverse]
  apply w.reverse.breakAt_reverse_isChain_eq

@[simp]
lemma decomposeTo_breakAt [Inhabited α] (w : WList α β) (P : α → Prop) [DecidablePred P] :
    w.DecomposeTo (w.breakAt P) where
  nonempty := breakAt_ne_nil
  append := (w.breakAt_appendList P).symm
  chain_eq := breakAt_isChain_eq w P

lemma nonempty_of_mem_breakAt_dropLast_tail' (w : WList α β) (P : α → Prop) [DecidablePred P]
    {Q : WList α β} (hQ : Q ∈ (w.reverse.breakAt P).dropLast.tail) : Q.Nonempty := by
  unfold breakAt at hQ
  match w with
  | nil x => by_cases hPx : P x <;> simp [hPx] at hQ
  | cons x e w =>
    by_cases hPx : P x <;> simp [hPx] at hQ
    · rw [breakAt_aux_append, ← concat_eq_append] at hQ
      simp only [concat_eq_append, ne_eq, cons_ne_self, not_false_eq_true,
        dropLast_append_of_ne_nil, dropLast_singleton, List.append_nil] at hQ
      exact nonempty_of_mem_breakAt_aux_tail w P hQ
    rw [tail_dropLast] at hQ
    exact nonempty_of_mem_breakAt_aux_tail w P <| mem_of_mem_dropLast hQ

lemma nonempty_of_mem_breakAt_dropLast_tail (w : WList α β) (P : α → Prop) [DecidablePred P]
    {Q : WList α β} (hQ : Q ∈ (w.breakAt P).dropLast.tail) : Q.Nonempty := by
  rw [← w.reverse_reverse] at hQ
  exact nonempty_of_mem_breakAt_dropLast_tail' w.reverse P hQ

lemma breakAt_reverse_tail_map_first_eq_vertex_filter_reverse (w : WList α β) (P : α → Prop)
    [DecidablePred P] : (w.reverse.breakAt P).tail.map (·.first) = w.reverse.vertex.filter P := by
  unfold breakAt
  match w with
  | nil x => by_cases hPx : P x <;> simp [hPx]
  | cons x e w =>
    by_cases hPx : P x <;> conv_lhs => simp only [reverse_cons, concat_reverse, reverse_reverse,
      hPx, ↓reduceIte]
    · conv_lhs => simp [breakAt_aux_eq_concat, -List.map_tail]
      simp [w.breakAt_aux_map_first_eq_vertex_filter P, hPx]
    simpa [w.breakAt_aux_map_first_eq_vertex_filter P]

lemma breakAt_tail_map_first_eq_vertex_filter (w : WList α β) (P : α → Prop) [DecidablePred P] :
    (w.breakAt P).tail.map first = w.vertex.filter P := by
  rw [← w.reverse_reverse, breakAt_reverse_tail_map_first_eq_vertex_filter_reverse, reverse_reverse]

lemma breakAt_tail_map_first_eq_inter (w : WList α β) (S : Set α) [DecidablePred (· ∈ S)] :
    {x | x ∈ (w.breakAt (· ∈ S)).tail.map first} = V(w) ∩ S := by
  ext x
  rw [breakAt_tail_map_first_eq_vertex_filter]
  simp

-- lemma nil_mem_breakAt_iff (w : WList α β) (P : α → Prop) [DecidablePred P] (x : α) :
--     nil x ∈ w.breakAt P ↔ (P w.first ∧ x = w.first) ∨ (P w.last ∧ x = w.last) := by
--   sorry

lemma exists_infix_of_prop {p q : α → Prop} (hfirst : p w.first) (hlast : q w.last) :
    ∃ w' : WList α β, w'.IsInfix w ∧ p w'.first ∧ q w'.last ∧ (∀ x ∈ w'.vertex.tail, ¬ p x) ∧
      (∀ x ∈ w'.vertex.dropLast, ¬ q x) := by
  classical
  exact ⟨w.betweenSets {x | p x} {x | q x}, betweenSets_isInfix w {x | p x} {x | q x},
    betweenSets_first_mem ⟨w.first, by simp, hfirst⟩,
    betweenSets_last_mem ⟨w.last, (w.suffixFromLast_last p) ▸ last_mem, hlast⟩,
    betweenSets_vertex_tail_not_prop w {x | p x} {x | q x},
    betweenSets_vertex_dropLast_not_prop w {x | p x} {x | q x}⟩

lemma exists_infix_of_exists_prop {p q : α → Prop} (hp : ∃ x ∈ w, p x) (hq : ∃ x ∈ w, q x) :
    ∃ w' : WList α β, w'.IsInfix w ∧ ((p w'.first ∧ q w'.last ∧ (∀ x ∈ w'.vertex.tail, ¬ p x) ∧
    (∀ x ∈ w'.vertex.dropLast, ¬ q x)) ∨ (q w'.first ∧ p w'.last ∧ (∀ x ∈ w'.vertex.tail, ¬ q x) ∧
    (∀ x ∈ w'.vertex.dropLast, ¬ p x))) := by
  classical
  obtain h | h := suffixFrom_vertex_filter_eq_vertex_filter w p q
  · have hp' : ∃ x ∈ w.suffixFrom p, q x := by
      obtain ⟨x, hxw, hqx⟩ := hq
      have hfilt : x ∈ w.vertex.filter (fun b => decide (q b)) := by simp [hxw, hqx]
      exact ⟨x, mem_vertex.mp (List.mem_filter.mp (h.symm ▸ hfilt)).1, hqx⟩
    let w' := w.suffixFrom p |>.prefixUntilLast q
    have hw'f : p w'.first := by simpa [w'] using suffixFrom_prop_first hp
    have hw'l : q w'.last := by simpa [w'] using prefixUntilLast_prop_last hp'
    obtain ⟨w'', hinfix, hpw''f, hqw''l, hpw'', hqw''⟩ := exists_infix_of_prop hw'f hw'l
    refine ⟨w'', ?_, Or.inl ⟨hpw''f, hqw''l, hpw'', hqw''⟩⟩
    exact hinfix.trans <| ((w.suffixFrom p).prefixUntilLast_isPrefix q).isInfix.trans
      (w.suffixFrom_isSuffix p).isInfix
  have hq' : ∃ x ∈ w.suffixFrom q, p x := by
    obtain ⟨x, hxw, hpx⟩ := hp
    have hfilt : x ∈ w.vertex.filter (fun b => decide (p b)) := by simp [hxw, hpx]
    exact ⟨x, mem_vertex.mp (List.mem_filter.mp (h.symm ▸ hfilt)).1, hpx⟩
  let w' := w.suffixFrom q |>.prefixUntilLast p
  have hw'f : q w'.first := by simpa [w'] using suffixFrom_prop_first hq
  have hw'l : p w'.last := by simpa [w'] using prefixUntilLast_prop_last hq'
  obtain ⟨w'', hinfix, hqw''f, hpw''l, hqw'', hpw''⟩ := exists_infix_of_prop hw'f hw'l
  refine ⟨w'', ?_, Or.inr ⟨hqw''f, hpw''l, hqw'', hpw''⟩⟩
  exact hinfix.trans <| ((w.suffixFrom q).prefixUntilLast_isPrefix p).isInfix.trans
    (w.suffixFrom_isSuffix q).isInfix

/-- If a proposition `P` holds at the first vertex of `w` but not the last,
then `w` has a directed edge `e` from `x` to `y` such that `x` satisfies `P` but `y` doesn't. -/
lemma exists_dInc_prop_not_prop {P : α → Prop} (hfirst : P w.first) (hlast : ¬ P w.last) :
    ∃ e x y, w.DInc e x y ∧ P x ∧ ¬ P y := by
  induction w with
  | nil => simp_all
  | cons u e w ih =>
    by_cases hP : P w.first
    · obtain ⟨f, x, y, h, hx, hy⟩ := ih hP (by simpa using hlast)
      exact ⟨f, x, y, h.cons .., hx, hy⟩
    exact ⟨e, u, w.first, DInc.cons_left .., hfirst, hP⟩

lemma exists_dInc_not_prop_prop {P : α → Prop} (hfirst : ¬ P w.first) (hlast : P w.last) :
    ∃ e x y, w.DInc e x y ∧ ¬ P x ∧ P y := by
  obtain ⟨e, x, y, h, hx, hy⟩ := exists_dInc_prop_not_prop (P := fun x ↦ ¬ P x) hfirst (by simpa)
  exact ⟨e, x, y, h, hx, by simpa using hy⟩

lemma exists_isLink_prop_not_prop {P : α → Prop} (hxw : x ∈ V(w)) (hT : P x) (hyw : y ∈ V(w))
    (hF : ¬ P y) : ∃ e x y, w.IsLink e x y ∧ P x ∧ ¬ P y := by
  obtain ⟨w₀, hsub, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_sublist_of_mem_mem hxw hyw
  · obtain ⟨e, x, y, h, hx, hy⟩ := exists_dInc_prop_not_prop hT hF
    exact ⟨e, x, y, (h.of_isSublist hsub).isLink, hx, hy⟩
  · rw [← w₀.reverse_reverse] at hF hT
    rw [reverse_first] at hF
    rw [reverse_last] at hT
    obtain ⟨e, x, y, h, hx, hy⟩ := exists_dInc_prop_not_prop hT hF
    refine ⟨e, x, y, ?_, hx, hy⟩
    rw [dInc_reverse_iff] at h
    exact (h.of_isSublist hsub).isLink.symm

end WList

end

/-! ## Relationships between operations -/

section

open Set Function List Nat WList

variable {α β : Type*} {u v x y z : α} {e e' f g : β} {S T U: Set α}
  {F F' : Set β} {w w' w₀ w₁ w₂ w₃ l l₁ l₂ l₃ : WList α β} {n : ℕ}

namespace WList

@[gcongr]
lemma IsPrefix.tail (h : w₁.IsPrefix w₂) (hne : w₁.Nonempty) : w₁.tail.IsPrefix w₂.tail := by
  simp_rw [← WList.drop_one]
  exact h.drop <| one_le_length_iff.mpr hne

@[gcongr] lemma IsSuffix.tail (h : w₁.IsSuffix w₂) : w₁.tail.IsSuffix w₂.tail := by
  simp_rw [← WList.drop_one]
  exact h.drop 1

@[gcongr] lemma IsInfix.tail (h : w₁.IsInfix w₂) (hne : w₁.Nonempty) : w₁.tail.IsInfix w₂.tail := by
  rw [isInfix_iff_exists_isPrefix_isSuffix] at h ⊢
  obtain ⟨w, h₁, h₂⟩ := h
  use w.tail, h₁.tail hne, h₂.tail

@[gcongr] lemma IsPrefix.dropLast (h : w₁.IsPrefix w₂) : w₁.dropLast.IsPrefix w₂.dropLast := by
  induction h with
  | nil w => simp
  | cons x e w₁ w₂ h ih =>
    obtain ⟨y, rfl⟩ | hne := w₁.exists_eq_nil_or_nonempty
    · simp
    rw [hne.dropLast_cons, (h.isSublist.nonempty hne).dropLast_cons]
    exact cons x e w₁.dropLast w₂.dropLast ih

@[gcongr] lemma IsSuffix.dropLast (h : w₁.IsSuffix w₂) (hne : w₁.Nonempty) :
    w₁.dropLast.IsSuffix w₂.dropLast := by
  rw [← reverse_isPrefix_reverse_iff, ← reverse_tail, ← reverse_tail]
  exact h.reverse_isPrefix_reverse.tail hne.reverse

@[gcongr] lemma IsInfix.dropLast (h : w₁.IsInfix w₂) (hne : w₁.Nonempty) :
    w₁.dropLast.IsInfix w₂.dropLast := by
  rw [isInfix_iff_exists_isPrefix_isSuffix] at h ⊢
  obtain ⟨w, h₁, h₂⟩ := h
  use w.dropLast, h₁.dropLast, h₂.dropLast (h₁.isSublist.nonempty hne)

@[simp]
lemma take_prefixUntilVertex [DecidableEq α] (hx : x ∈ w) :
    w.take (w.idxOf x) = w.prefixUntilVertex x := by
  induction w with
  | nil u =>
    simp only [mem_nil_iff] at hx
    subst hx
    simp [take, prefixUntilVertex, prefixUntil]
  | cons u e w ih =>
    obtain rfl | hne := eq_or_ne x u
    · simp [prefixUntilVertex, prefixUntil, idxOf_cons_self]
    · simp only [mem_cons_iff, hne, false_or] at hx
      simp only [idxOf_cons_ne hne.symm, take_cons_succ, prefixUntilVertex_cons_of_ne _ hne.symm,
        cons.injEq, true_and]
      exact ih hx

@[simp]
lemma drop_suffixFromVertex [DecidableEq α] (hx : x ∈ w) :
    w.drop (w.idxOf x) = w.suffixFromVertex x := by
  induction w with
  | nil u =>
    simp only [mem_nil_iff] at hx
    subst hx
    simp [suffixFromVertex]
  | cons u e w ih =>
    obtain rfl | hne := eq_or_ne x u
    · simp [suffixFromVertex, idxOf_cons_self]
    · simp only [mem_cons_iff, hne, false_or] at hx
      simp only [drop_cons_succ, idxOf_cons_ne hne.symm, suffixFromVertex_cons_of_ne _ hne.symm]
      exact ih hx

lemma suffixFromVertex_isSuffix_of_idxOf_le [DecidableEq α] {w : WList α β} {vl uf : α}
    (hvl : vl ∈ w) (huf : uf ∈ w) (hle : w.idxOf vl ≤ w.idxOf uf) :
    (w.suffixFromVertex uf).IsSuffix (w.suffixFromVertex vl) := by
  rw [← drop_suffixFromVertex hvl, ← drop_suffixFromVertex huf, ← Nat.sub_add_cancel hle,
    ← drop_drop]
  exact drop_isSuffix (w.drop (w.idxOf vl)) (w.idxOf uf - w.idxOf vl)

lemma drop_eq_suffixFromVertex_of_idxOf [DecidableEq α] (hx : x ∈ w) (hn : n = w.idxOf x) :
    w.drop n = w.suffixFromVertex x := by
  rw [hn, drop_suffixFromVertex hx]

lemma take_length_prefixUntilVertex [DecidableEq α] (hx : x ∈ w) :
    w.take (w.prefixUntilVertex x).length = w.prefixUntilVertex x := by
  rw [prefixUntilVertex_length hx, take_prefixUntilVertex hx]

lemma prefixUntilVertex_concat_of_exists [DecidableEq α] (h : v ∈ w) :
    (w.concat e x).prefixUntilVertex v = w.prefixUntilVertex v :=
  prefixUntil_concat_of_exists (by use v)

lemma suffixFromVertex_concat_of_exists [DecidableEq α]  (w : WList α β) (hb : v ∈ w ):
    (w.concat e x).suffixFromVertex v = (w.suffixFromVertex v).concat e x := by
  have hrw : (w.concat e x).suffixFromVertex v = (w.concat e x).suffixFrom (· = v) := by exact rfl
  have h : ∃ u ∈ w, (· = v) u := by use v
  have hrw' : (w.suffixFrom fun x ↦ x = v) = w.suffixFromVertex v := by exact rfl
  rw[hrw, suffixFrom_concat_of_exists w (· = v) h, hrw' ]

lemma suffixFromVertex_concat_of_forall [DecidableEq α]  (w : WList α β) (hb : x ∉ w ):
    (w.concat e x).suffixFromVertex x = nil x := by
  have hrw : (w.concat e x).suffixFromVertex x = (w.concat e x).suffixFrom (· = x) := by exact rfl
  have h : ∀ u ∈ w, ¬ (· = x) u := by
    exact fun u a ↦ ne_of_mem_of_not_mem a hb
  rw[hrw, suffixFrom_concat_of_forall w (· = x) h ]

section Dedup

variable [DecidableEq α]

lemma dedup_cons_eq_ite (x : α) (e : β) (w : WList α β) :
    (cons x e w).dedup = if x ∈ w then dedup (w.suffixFromVertex x) else cons x e w.dedup := by
  simp [dedup]

lemma dedup_cons_of_mem (hxw : x ∈ w) (e) : (cons x e w).dedup = dedup (w.suffixFromVertex x) := by
  simp [dedup, hxw]

lemma dedup_cons_of_notMem (hxw : x ∉ w) (e) :
    (cons x e w).dedup = cons x e (dedup w) := by
  simp [dedup, hxw]

@[simp]
lemma dedup_first (w : WList α β) : w.dedup.first = w.first := by
  cases w with
  | nil => simp
  | cons u e w =>
    have hle := (w.suffixFromVertex_isSuffix u).length_le
    simp only [dedup, apply_ite, first_cons, ite_eq_right_iff]
    rw [dedup_first]
    exact fun huw ↦ suffixFrom_prop_first (P := (· = u)) ⟨_, huw, rfl⟩
termination_by w.length

@[simp]
lemma dedup_last (w : WList α β) : w.dedup.last = w.last := by
  cases w with
  | nil => simp
  | cons u e w =>
    have hle := (w.suffixFromVertex_isSuffix u).length_le
    simp only [last_cons]
    by_cases huw : u ∈ w
    · rw [dedup_cons_of_mem huw, dedup_last, suffixFromVertex_last]
    rw [dedup_cons_of_notMem huw, last_cons, dedup_last]
termination_by w.length

lemma dedup_isSublist (w : WList α β) : w.dedup.IsSublist w := by
  cases w with
  | nil => simp
  | cons u e w =>
    have hle := (w.suffixFromVertex_isSuffix u).length_le
    by_cases huw : u ∈ w
    · rw [dedup_cons_of_mem huw]
      refine (w.suffixFromVertex _).dedup_isSublist.trans ?_
      exact (w.suffixFromVertex_isSuffix _).isSublist.trans <| by simp
    rw [dedup_cons_of_notMem huw]
    exact (dedup_isSublist w).cons₂ _ _ (by simp)
termination_by w.length

lemma dedup_vertex_nodup (w : WList α β) : w.dedup.vertex.Nodup := by
  cases w with
  | nil => simp
  | cons u e w =>
    have hle := (w.suffixFromVertex_isSuffix u).length_le.eq_or_lt
    by_cases huw : u ∈ w
    · rw [dedup_cons_of_mem huw]
      apply dedup_vertex_nodup
    simp only [dedup_cons_of_notMem huw, cons_vertex, nodup_cons, mem_vertex]
    exact ⟨mt w.dedup_isSublist.sublist.mem huw, w.dedup_vertex_nodup⟩
termination_by w.length

lemma dedup_eq_self (hw : w.vertex.Nodup) : w.dedup = w := by
  induction w with
  | nil => simp
  | cons u e w ih =>
    simp only [cons_vertex, nodup_cons, mem_vertex] at hw
    rw [dedup_cons_of_notMem hw.1, ih hw.2]

lemma dedup_eq_self_iff : w.dedup = w ↔ w.vertex.Nodup :=
  ⟨fun h ↦ by rw [← h]; exact dedup_vertex_nodup w, dedup_eq_self⟩

lemma dedup_isSublist_deloop (w : WList α β) : w.dedup.IsSublist w.deloop := by
  match w with
  | nil x => simp
  | cons u e w' =>
    by_cases huw : u ∈ w'
    · have hle := (w'.suffixFromVertex_isSuffix u).length_le
      rw [dedup_cons_of_mem huw, deloop_cons_eq_ite]
      split_ifs with heq
      · subst heq
        exact (w'.suffixFromVertex w'.first).dedup_isSublist_deloop.trans
          (deloop_isSublist_mono (w'.suffixFromVertex_isSuffix _).isSublist)
      exact (w'.suffixFromVertex u).dedup_isSublist_deloop.trans
      <| (deloop_isSublist_mono (w'.suffixFromVertex_isSuffix _).isSublist).cons ..
    rw [dedup_cons_of_notMem huw, deloop_cons_eq_ite]
    split_ifs with heq
    · subst heq
      exact absurd (w'.deloop_first ▸ first_mem : w'.first ∈ w'.deloop) (mt mem_deloop_iff.mp huw)
    exact w'.dedup_isSublist_deloop.cons₂ _ _ (by simp)
termination_by w.length

end Dedup

/-- Bypass repeated vertices while preserving endpoints and nonemptiness.
For different endpoints, apply `dedup` to the entire list. For equal endpoints,
retain the first edge and apply `dedup` to the tail. -/
def cycleBypass [DecidableEq α] : WList α β → WList α β
  | .nil x => .nil x
  | .cons x e w => if x = w.last then cons x e w.dedup else (cons x e w).dedup

@[simp]
lemma cycleBypass_first [DecidableEq α] (w : WList α β) : w.cycleBypass.first = w.first := by
  cases w with
  | nil x => rfl
  | cons x e w => simp only [cycleBypass]; split_ifs <;> simp

@[simp]
lemma cycleBypass_last [DecidableEq α] (w : WList α β) : w.cycleBypass.last = w.last := by
  cases w with
  | nil x => rfl
  | cons x e w => simp only [cycleBypass]; split_ifs <;> simp

lemma cycleBypass_isSublist [DecidableEq α] (w : WList α β) : w.cycleBypass.IsSublist w := by
  cases w with
  | nil x => exact isSublist_refl _
  | cons x e w =>
    simp only [cycleBypass]
    split_ifs
    · exact w.dedup_isSublist.cons₂ x e (by simp)
    · exact (cons x e w).dedup_isSublist

lemma cycleBypass_nonempty [DecidableEq α] {w : WList α β} (hw : w.Nonempty) :
    w.cycleBypass.Nonempty := by
  obtain ⟨x, e, w, rfl⟩ := hw.exists_cons
  simp only [cycleBypass]
  split_ifs with heq
  · simp
  · apply not_nil_iff.mp
    intro hnil
    exact heq (by simpa using hnil.first_eq_last)

@[simp]
lemma cycleBypass_nonempty_iff [DecidableEq α] : w.cycleBypass.Nonempty ↔ w.Nonempty :=
  ⟨fun h ↦ w.cycleBypass_isSublist.nonempty h, cycleBypass_nonempty⟩

/-- `cycleBypass` fixes vertex-simple lists and closed lists with vertex-simple tails. -/
lemma cycleBypass_eq_self_iff [DecidableEq α] :
    w.cycleBypass = w ↔ w.vertex.Nodup ∨ (w.first = w.last ∧ w.tail.vertex.Nodup) := by
  cases w with
  | nil x => simp [cycleBypass]
  | cons x e w =>
    simp only [cycleBypass]
    split_ifs with heq
    · simp only [cons.injEq, true_and, dedup_eq_self_iff, cons_vertex, List.nodup_cons,
        first_cons, last_cons, tail_cons, heq, true_and]
      tauto
    · simp [dedup_eq_self_iff, heq]

@[simp]
lemma cycleBypass_cycleBypass [DecidableEq α] (w : WList α β) :
    w.cycleBypass.cycleBypass = w.cycleBypass := by
  apply cycleBypass_eq_self_iff.mpr
  cases w with
  | nil x => simp [cycleBypass]
  | cons x e w =>
    simp only [cycleBypass]
    split_ifs with heq
    · exact Or.inr ⟨by simpa using heq, by simpa using w.dedup_vertex_nodup⟩
    · exact Or.inl (cons x e w).dedup_vertex_nodup

end WList

end
