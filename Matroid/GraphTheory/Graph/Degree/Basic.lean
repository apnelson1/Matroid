module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENat
public import Matroid.GraphTheory.Graph.Finite

import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.T5
import Matroid.ForMathlib.Card
import Matroid.ForMathlib.ENat
import Matroid.ForMathlib.Tactic.ENatToNat
import Matroid.ForMathlib.Topology.ENat


@[expose] public section

lemma List.eq_of_sum_eq_le {α : Type*} [AddCommMonoid α] [PartialOrder α] [AddLeftStrictMono α]
    [AddRightStrictMono α] [AddLeftMono α] {l : List (α × α)}
    (hle : ∀ x ∈ l, x.1 ≤ x.2) (hsum : l.unzip.1.sum = l.unzip.2.sum) : l.unzip.1 = l.unzip.2 := by
  match l with
  | [] => simp
  | (x, y) :: tail =>
    simp_all only [mem_cons, forall_eq_or_imp, Prod.forall, unzip_cons, unzip_fst, unzip_snd,
      sum_cons, cons.injEq, map_inj_left]
    obtain ⟨hxy, hle⟩ := hle
    rw [add_eq_add_iff_eq_and_eq hxy (by apply List.sum_le_sum; simpa)] at hsum
    refine ⟨hsum.1, ?_⟩
    simpa using tail.eq_of_sum_eq_le (by simpa) (by simp [hsum.2])

open Set

variable {α β : Type*} {x y z u v w : α} {e f : β} {G H : Graph α β}

namespace Graph

lemma disjoint_isLoopAt_isNonLoopAt : Disjoint {e | G.IsLoopAt e x} {e | G.IsNonloopAt e x} := by
  simp +contextual only [disjoint_left, mem_ofPred_eq]
  exact fun e h ↦ h.not_isNonloopAt _

lemma endSet_encard_le (G : Graph α β) (e : β) : (G.endSet e).encard ≤ 2 := by
  by_cases heE : e ∈ E(G)
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet heE
    rw [h.endSet_eq]
    exact encard_pair_le x y
  simp [endSet_eq_of_notMem heE]

@[simp]
lemma subsingleton_setOf_isLink (G : Graph α β) (e : β) (x : α) :
    {y | G.IsLink e x y}.Subsingleton := by
  simp only [Set.Subsingleton, mem_ofPred_eq]
  exact fun y hy z hz ↦ hy.right_unique hz

@[simp]
lemma endSet_finite (G : Graph α β) (e : β) : (G.endSet e).Finite :=
  finite_of_encard_le_coe <| G.endSet_encard_le e

/-- The 'incidence function' of a graph `G`. If `e : β` and `x : α`,
then `G.incFun e x` is equal to `0` if `e` is not incident to `x`,
`1` if `e` is a nonloop edge at `x` and `2` if `e` is a loop edge at `x`.
It is defined this way so that `G.incFun e` sums to two for each `e ∈ E(G)`,
which is natural for the handshake theorem and linear algebra on graphs.

The definition is contrivedly written in terms of `ncard` so it
does not require any explicit decidability assumptions. -/
noncomputable def incFun (G : Graph α β) (e : β) : α →₀ ℕ where
  support := (G.endSet_finite e).toFinset
  toFun x := {y | G.IsLink e x y}.ncard + ({y | G.IsLink e x y} ∩ {x}).ncard
  mem_support_toFun x := by
    obtain ⟨y, hy⟩ | hx := em <| G.Inc e x
    · simp [hy.isLink_iff_eq]
      exact hy.inc_left
    simp [hx, isLink_iff_inc]

lemma IsLink.incFun_support_eq [DecidableEq α] (h : G.IsLink e x y) :
    (G.incFun e).support = {x, y} := by
  simp [incFun, h.endSet_eq]

@[simp] lemma _root_.Set.singleton_inter_eq (x : α) (s : Set α) [Decidable (x ∈ s)] :
    {x} ∩ s = if x ∈ s then {x} else ∅ := by
  split_ifs <;> simpa

@[simp] lemma _root_.Set.inter_singleton_eq (x : α) (s : Set α) [Decidable (x ∈ s)] :
    s ∩ {x} = if x ∈ s then {x} else ∅ := by
  split_ifs <;> simpa

-- noncomputable def incFun (G : Graph α β) (e : β) : α →₀ ℕ :=
--   (G.eIncFun e).mapRange ENat.toNat (by simp)

lemma incFun_eq_zero_of_notMem (he : e ∉ E(G)) : G.incFun e = 0 := by
  simp [DFunLike.ext_iff, incFun, not_isLink_of_notMem_edgeSet he]

lemma incFun_le_two (G : Graph α β) (e : β) (x : α) : G.incFun e x ≤ 2 := by
  obtain ⟨y, hy⟩ | hx := em <| G.Inc e x
  · suffices 1 + _ ≤ 2 by simpa [incFun, hy.isLink_iff_eq]
    have := ncard_singleton_inter y {x}
    omega
  simp [incFun, isLink_iff_inc, hx]

lemma IsNonloopAt.eIncFun_eq_one (h : G.IsNonloopAt e x) : G.incFun e x = 1 := by
  obtain ⟨y, hne, hxy⟩ := h
  simp [incFun, hxy.isLink_iff_eq, (show Disjoint {y} {x} by simpa).inter_eq]

@[simp]
lemma incFun_eq_one_iff : G.incFun e x = 1 ↔ G.IsNonloopAt e x := by
  obtain (⟨y, hxy⟩ | hex) := em <| G.Inc e x
  · simp [incFun, hxy.isLink_iff_eq, IsNonloopAt, toFinite ({y} ∩ {x}), eq_comm (a := x)]
  simp [incFun, mt IsLink.inc_left hex, mt IsNonloopAt.inc hex]

lemma IsNonloopAt.incFun_eq_one (h : G.IsNonloopAt e x) : G.incFun e x = 1 :=
  incFun_eq_one_iff.2 h

@[simp]
lemma incFun_eq_two_iff : G.incFun e x = 2 ↔ G.IsLoopAt e x := by
  obtain (⟨y, hxy⟩ | hex) := em <| G.Inc e x
  · suffices 1 + _ = 2 ↔ x = y by simpa [incFun, hxy.isLink_iff_eq, ← isLink_self_iff]
    obtain rfl | hne := eq_or_ne y x
    · simp
    simp [(show Disjoint {y} {x} by simpa).inter_eq, hne.symm]
  simp [incFun, mt IsLink.inc_left hex, mt IsLoopAt.inc hex]
alias ⟨_, IsLoopAt.incFun_eq_two⟩ := incFun_eq_two_iff

lemma Inc.incFun_ne_zero (h : G.Inc e x) : G.incFun e x ≠ 0 := by
  obtain h | h := h.isLoopAt_or_isNonloopAt
  · simp [h.incFun_eq_two]
  simp [h.incFun_eq_one]

lemma Inc.one_le_incFun (h : G.Inc e x) : 1 ≤ G.incFun e x := by
  rw [Nat.one_le_iff_ne_zero]
  exact h.incFun_ne_zero

@[simp]
lemma incFun_eq_zero_iff : G.incFun e = 0 ↔ e ∉ E(G) := by
  refine ⟨fun h he ↦ ?_, incFun_eq_zero_of_notMem⟩
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  obtain hx | hx := hxy.inc_left.isLoopAt_or_isNonloopAt
  · have := h ▸ hx.incFun_eq_two
    simp at this
  have := h ▸ hx.incFun_eq_one
  simp at this

lemma sum_incFun_eq_two (he : e ∈ E(G)) : (G.incFun e).sum (fun _ x ↦ x) = 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  obtain rfl | hne := eq_or_ne x y
  · simp [Finsupp.sum, hxy.incFun_support_eq, show G.IsLoopAt e x from hxy]
  simp only [Finsupp.sum, hxy.incFun_support_eq, Finset.sum_pair hne]
  rw [incFun_eq_one_iff.2 ⟨x, hne, hxy.symm⟩, incFun_eq_one_iff.2 ⟨y, hne.symm, hxy⟩]

@[simp]
lemma incFun_vertex_eq_zero_iff : G.incFun e x = 0 ↔ ¬ G.Inc e x := by
  refine ⟨fun h hinc ↦ hinc.incFun_ne_zero h, fun h ↦ ?_⟩
  simp only [incFun, Finsupp.coe_mk, Nat.add_eq_zero_iff]
  have hrw (y) : ¬ G.IsLink e x y := mt IsLink.inc_left h
  simp [hrw]

lemma map_incFun (G : Graph α β) {α' : Type*} {φ : α → α'} (hf : InjOn φ V(G)) (e : β)
    (hx : x ∈ V(G)) : (G.map φ).incFun e (φ x) = G.incFun e x := by
  obtain h0 | h1 | h2 :
    G.incFun e x = 0 ∨ G.incFun e x = 1 ∨ G.incFun e x = 2 := by grind [G.incFun_le_two e x]
  · rw [h0]
    simp only [incFun_vertex_eq_zero_iff, map_inc, not_exists, not_and] at *
    refine fun x' hx' heq ↦ h0 ?_
    rwa [hf hx hx'.vertex_mem heq]
  · rw [h1]
    simp_rw [incFun_eq_one_iff, IsNonloopAt, map_isLink] at *
    obtain ⟨y, hyx, he⟩ := h1
    refine ⟨φ y, ?_, x, y, he, rfl, rfl⟩
    rwa [Ne, hf.eq_iff he.right_mem he.left_mem]
  rw [h2]
  rw [incFun_eq_two_iff, map_isLoopAt] at *
  exact ⟨x, x, h2, rfl, rfl⟩

lemma edgeMap_incFun (G : Graph α β) {β' : Type*} {φ : β → β'} {hφ} {e : β} (he : e ∈ E(G)) :
    (G.edgeMap φ hφ).incFun (φ e) = G.incFun e := by
  ext x
  obtain h0 | h1 | h2 :
    G.incFun e x = 0 ∨ G.incFun e x = 1 ∨ G.incFun e x = 2 := by grind [G.incFun_le_two e x]
  · rw [h0]
    simp only [incFun_vertex_eq_zero_iff, Inc, not_exists, edgeMap_isLink, not_and] at *
    refine fun y f hef hf ↦ h0 y ?_
    rwa [hφ _ he _ hf.edge_mem hef.symm]
  · rw [h1]
    simp only [incFun_eq_one_iff, IsNonloopAt, ne_eq, edgeMap_isLink] at h1 ⊢
    contrapose! h1
    exact fun y hyx he' ↦ h1 y hyx e rfl he'
  rw [h2]
  simp only [incFun_eq_two_iff, IsLoopAt, edgeMap_isLink] at h2 ⊢
  exact ⟨e, rfl, h2⟩

lemma edgeMap_incFun_of_injective (G : Graph α β) {β' : Type*} {φ : β → β'} (hφ : φ.Injective) {e} :
    (G.edgeMap φ (by simp +contextual [hφ.eq_iff])).incFun (φ e) = G.incFun e := by
  by_cases he : e ∈ E(G)
  · rw [G.edgeMap_incFun he]
  rw [incFun_eq_zero_iff.2 he, incFun_eq_zero_iff.2 (by grind)]

lemma map_incFun_of_injective (G : Graph α β) {α' : Type*} {φ : α → α'} (hφ : φ.Injective) (e : β) :
    (G.map φ).incFun e (φ x) = G.incFun e x := by
  by_cases hx : x ∈ V(G)
  · rwa [map_incFun _ hφ.injOn]
  rw [incFun_vertex_eq_zero_iff.2 (by grind), incFun_vertex_eq_zero_iff.2 (by grind)]

/-! ### Vertex Degrees -/

/-- The degree of a vertex as a term in `ℕ∞`. -/
noncomputable def eDegree (G : Graph α β) (v : α) : ℕ∞ := ∑' e, G.incFun e v

/-- The degree of a vertex as a term in `ℕ` (with value zero if the degree is infinite). -/
noncomputable def degree (G : Graph α β) (v : α) : ℕ := (G.eDegree v).toNat

lemma eDegree_eq_tsum_mem : G.eDegree x = ∑' e : E(G, x), (G.incFun e x : ℕ∞) :=
  symm <| tsum_subtype_eq_of_support_subset (f := fun e ↦ (G.incFun e x : ℕ∞)) <| by simp

lemma eDegree_le_two_mul_encard_setOf_inc (G : Graph α β) (v : α) :
    G.eDegree v ≤ 2 * E(G, v).encard := by
  rw [eDegree_eq_tsum_mem, ← ENat.tsum_one, mul_tsum]
  exact tsum_le_tsum <| by simp [Pi.le_def, G.incFun_le_two]

lemma eDegree_le_two_mul_card_edgeSet (G : Graph α β) (v : α) : G.eDegree v ≤ 2 * E(G).encard := by
  refine (G.eDegree_le_two_mul_encard_setOf_inc v).trans ?_
  have : E(G, v).encard ≤ E(G).encard := encard_le_encard fun _ he ↦ he.edge_mem
  simpa

@[simp]
lemma natCast_degree_eq (G : Graph α β) [G.LocallyFinite] (v : α) :
    (G.degree v : ℕ∞) = G.eDegree v := by
  rw [degree, ENat.natCast_toNat_eq_self, ← lt_top_iff_ne_top]
  refine (G.eDegree_le_two_mul_encard_setOf_inc v).trans_lt ?_
  simp [lt_top_iff_ne_top, Ne, G.finite_incEdges]

lemma eDegree_map (G : Graph α β) (v : α) {α' : Type*} {φ : α → α'} (h : InjOn φ V(G))
    (hv : v ∈ V(G)) : (G.map φ).eDegree (φ v) = G.eDegree v := by
  simp_rw [eDegree, G.map_incFun h _ hv]

lemma eDegree_map_of_injective (G : Graph α β) (v : α) {α' : Type*} {φ : α → α'} (h : φ.Injective) :
    (G.map φ).eDegree (φ v) = G.eDegree v := by
  simp_rw [eDegree, G.map_incFun_of_injective h]

lemma eDegree_edgeMap (G : Graph α β) (v : α) {β' : Type*} {φ : β → β'} (hφ : InjOn φ E(G)) :
    (G.edgeMap φ (by simp +contextual [hφ.eq_iff])).eDegree v = G.eDegree v := by
  simp_rw [eDegree]
  generalize_proofs h
  rw [← tsum_subtype_eq_of_support_subset (s := φ '' E(G)),
    ← tsum_subtype_eq_of_support_subset (s := E(G)),
    tsum_image (f := fun x ↦ (((G.edgeMap φ h).incFun x) v : ℕ∞)) hφ]
  · convert rfl with e
    rw [G.edgeMap_incFun e.2]
  · suffices ∀ x, G.Inc x v → x ∈ E(G) by simpa
    exact fun _ ↦ Inc.edge_mem
  suffices ∀ f e, φ e = f → G.Inc e v → ∃ e' ∈ E(G), φ e' = f by simpa
  grind

@[simp]
lemma eDegree_lt_top [G.LocallyFinite] : G.eDegree x < ⊤ := by
  rw [← natCast_degree_eq]
  exact ENat.natCast_lt_top (G.degree x)

@[simp]
lemma eDegree_ne_top [G.LocallyFinite] : G.eDegree x ≠ ⊤ :=
  eDegree_lt_top.ne

@[simp]
lemma eDegree_eq_top (hx : G.eDegree x = ⊤) : ¬ G.LocallyFinite :=
  fun _ ↦ eDegree_ne_top hx

lemma eDegree_eq_zero_iff_inc : G.eDegree v = 0 ↔ ∀ e, ¬ G.Inc e v := by
  simp [eDegree]

lemma eDegree_eq_zero_iff_adj : G.eDegree v = 0 ↔ ∀ x, ¬ G.Adj v x := by
  simp only [eDegree, tsum_eq_zero_iff, Nat.cast_eq_zero, incFun_vertex_eq_zero_iff]
  exact ⟨fun h x ⟨e, hvx⟩ ↦ h e hvx.inc_left, fun h e ⟨y, hev⟩ ↦ h y hev.adj⟩

lemma degree_eq_zero_iff_inc [G.LocallyFinite] : G.degree v = 0 ↔ ∀ e, ¬ G.Inc e v := by
  rw [← ENat.natCast_inj, natCast_degree_eq, Nat.cast_zero, eDegree_eq_zero_iff_inc]

lemma degree_ne_zero_iff_inc [G.LocallyFinite] : G.degree v ≠ 0 ↔ ∃ e, G.Inc e v := by
  have := (G.degree_eq_zero_iff_inc (v := v)).not
  push Not at this
  exact this

lemma degree_eq_zero_iff_adj [G.LocallyFinite] : G.degree v = 0 ↔ ∀ x, ¬ G.Adj v x := by
  rw [← ENat.natCast_inj, natCast_degree_eq, Nat.cast_zero, eDegree_eq_zero_iff_adj]

lemma degree_ne_zero_iff_adj [G.LocallyFinite] : G.degree v ≠ 0 ↔ ∃ x, G.Adj v x := by
  have := (G.degree_eq_zero_iff_adj (v := v)).not
  push Not at this
  exact this

lemma eDegree_eq_zero_of_notMem (hv : v ∉ V(G)) : G.eDegree v = 0 := by
  simp [eDegree_eq_tsum_mem, show ∀ e, ¬ G.Inc e v from fun e h ↦ hv h.vertex_mem]

lemma degree_eq_zero_of_notMem (hv : v ∉ V(G)) : G.degree v = 0 := by
  simp [degree, eDegree_eq_zero_of_notMem hv]

lemma degree_eq_fintype_sum [Fintype β] (G : Graph α β) (v : α) :
    G.degree v = ∑ e, G.incFun e v := by
  rw [degree, eDegree, tsum_eq_sum (s := Finset.univ) (by simp), ← ENat.natCast_inj,
    Nat.cast_sum, ENat.natCast_toNat]
  exact WithTop.sum_ne_top.2 fun i _ ↦ WithTop.coe_ne_top

lemma degree_eq_finsum (G : Graph α β) (v : α) : G.degree v = ∑ᶠ e, G.incFun e v := by
  obtain hfin | hinf := E(G, v).finite_or_infinite
  · rw [degree, eDegree, tsum_eq_sum (s := hfin.toFinset) (by simp), ← ENat.natCast_inj,
      ENat.natCast_toNat, finsum_eq_sum_of_support_subset (s := hfin.toFinset), Nat.cast_sum]
    · simp
    intro h
    replace h := ((WithTop.sum_eq_top (s := hfin.toFinset) (f := fun e ↦ (G.incFun e v : ℕ∞)))).1 h
    obtain ⟨e, he, h_eq⟩ := h
    exact ENat.natCast_ne_top _ h_eq
  rw [degree, eDegree, ENat.toNat_eq_zero.2 (.inr _), ← finsum_of_infinite_support]
  · exact hinf.mono fun e hev ↦ by simpa
  rw [ENat.tsum_eq_top_iff]
  exact .inl <| hinf.mono fun e hev ↦ by simpa

@[simp]
lemma finsum_incFun_eq (he : e ∈ E(G)) : ∑ᶠ v, G.incFun e v = 2 := by
  rw [← G.sum_incFun_eq_two he, Finsupp.sum, finsum_eq_finsetSum_of_support_subset]
  simp

@[simp]
lemma tsum_incFun_eq (he : e ∈ E(G)) : ∑' v, (G.incFun e v : ℕ∞) = 2 := by
  convert (ENat.natCast_inj).2 <| G.sum_incFun_eq_two he
  rw [Finsupp.sum, tsum_eq_sum' (s := (G.incFun e).support) (by simp)]
  simp only [Nat.cast_sum]

lemma IsLoopAt.two_le_eDegree (h : G.IsLoopAt e x) : 2 ≤ G.eDegree x := by
  rw [eDegree]
  convert le_tsum (fun e ↦ (G.incFun e x : ℕ∞)) e
  simp [h.incFun_eq_two]

lemma IsNonloopAt.one_le_eDegree (h : G.IsNonloopAt e x) : 1 ≤ G.eDegree x := by
  rw [eDegree]
  convert le_tsum (fun e ↦ (G.incFun e x : ℕ∞)) e
  simp [h.incFun_eq_one]

lemma Inc.one_le_eDegree (h : G.Inc e x) : 1 ≤ G.eDegree x := by
  obtain h | h := h.isLoopAt_or_isNonloopAt
  · exact le_trans (by simp) h.two_le_eDegree
  exact h.one_le_eDegree

lemma IsLoopAt.two_le_degree [G.LocallyFinite] (h : G.IsLoopAt e x) : 2 ≤ G.degree x := by
  rw [← ENat.natCast_le_natCast, natCast_degree_eq]
  exact h.two_le_eDegree

lemma Inc.one_le_degree [G.LocallyFinite] (h : G.Inc e x) : 1 ≤ G.degree x := by
  rw [← ENat.natCast_le_natCast, natCast_degree_eq]
  exact h.one_le_eDegree

lemma IsNonloopAt.one_le_degree [G.LocallyFinite] (h : G.IsNonloopAt e x) : 1 ≤ G.degree x :=
  h.inc.one_le_degree

@[simp]
lemma support_degree_subset (G : Graph α β) : Function.support G.degree ⊆ V(G) :=
  fun _ hx ↦ by_contra fun hxv ↦ hx <| degree_eq_zero_of_notMem hxv

@[simp]
lemma support_eDegree_subset (G : Graph α β) : Function.support G.eDegree ⊆ V(G) :=
  fun _ hx ↦ by_contra fun hxv ↦ hx <| eDegree_eq_zero_of_notMem hxv

theorem handshake_eDegree (G : Graph α β) : ∑' v, G.eDegree v = 2 * E(G).encard := by
  simp_rw [eDegree]
  rw [tsum_comm, ← ENat.tsum_subtype_const',
    ← tsum_subtype_eq_of_support_subset (s := E(G)) (by simpa using fun _ _ ↦ Inc.edge_mem)]
  simp

theorem handshake_eDegree_subtype (G : Graph α β) :
    ∑' (v : V(G)), G.eDegree v = 2 * E(G).encard := by
  rw [← handshake_eDegree, tsum_subtype_eq_of_support_subset]
  refine fun x (hx : G.eDegree x ≠ 0) ↦ ?_
  obtain ⟨e, hex⟩ : ∃ e, G.Inc e x := by simpa [eDegree] using hx
  exact hex.vertex_mem

lemma handshake_degree_subtype (G : Graph α β) [G.Finite] :
    ∑ᶠ v ∈ V(G), G.degree v = 2 * E(G).ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ G.vertexSet_finite, ← ENat.natCast_inj,
    Nat.cast_sum, ← tsum_eq_sum (L := SummationFilter.unconditional _)]
  · simp only [natCast_degree_eq, Nat.cast_mul, Nat.cast_ofNat]
    rw [handshake_eDegree, G.edgeSet_finite.cast_ncard_eq]
  simp +contextual [eDegree_eq_zero_of_notMem]

lemma handshake_degree_finset (G : Graph α β) [G.Finite] :
    ∑ v ∈ G.vertexSet_finite.toFinset, G.degree v = 2 * G.edgeSet_finite.toFinset.card := by
  rw [← ncard_eq_toFinset_card _ G.edgeSet_finite,
    ← finsum_mem_eq_finite_toFinset_sum _ G.vertexSet_finite, handshake_degree_subtype]

/-- This should only need `LocallyFinite` -/
lemma handshake (G : Graph α β) [G.Finite] : ∑ᶠ v, G.degree v = 2 * E(G).ncard := by
  rw [← handshake_degree_subtype, ← finsum_mem_univ, finsum_mem_inter_support_eq]
  rw [univ_inter, eq_comm, inter_eq_right]
  exact G.support_degree_subset

lemma eDegree_eq_encard_add_encard (G : Graph α β) (x : α) : G.eDegree x =
    2 * {e | G.IsLoopAt e x}.encard + {e | G.IsNonloopAt e x}.encard := by
  have hrw : E(G, x) = {e | G.IsLoopAt e x} ∪ {e | G.IsNonloopAt e x} := by
    simp +contextual [iff_def, Set.ext_iff, Inc.isLoopAt_or_isNonloopAt, or_imp,
      IsLoopAt.inc, IsNonloopAt.inc]
  rw [eDegree_eq_tsum_mem]
  rw [tsum_congr_set_coe (fun e ↦ (G.incFun e x : ℕ∞)) hrw,
    tsum_union_of_disjoint (f := (fun e ↦ (G.incFun e x : ℕ∞))) disjoint_isLoopAt_isNonLoopAt]
  have hrw2 : ∀ e : {e | G.IsLoopAt e x}, (G.incFun e x : ℕ∞) = 2 :=
    fun ⟨e, he⟩ ↦ by simp [he.incFun_eq_two]
  have hrw1 : ∀ e : {e | G.IsNonloopAt e x}, (G.incFun e x : ℕ∞) = 1 :=
    fun ⟨e, he⟩ ↦ by simp [he.incFun_eq_one]
  simp_rw [hrw2, hrw1, ENat.tsum_subtype_const, one_mul]

lemma encard_setOf_inc_le_eDegree (G : Graph α β) (x : α) :
    E(G, x).encard ≤ G.eDegree x := by
  rw [← ENat.tsum_one, eDegree_eq_tsum_mem]
  exact tsum_le_tsum fun ⟨e, (he : G.Inc e x)⟩ ↦ by simpa using he.one_le_incFun

lemma degree_eq_ncard_add_ncard (G : Graph α β) [G.LocallyFinite] (x : α) :
    G.degree x = 2 * {e | G.IsLoopAt e x}.ncard + {e | G.IsNonloopAt e x}.ncard := by
  rw [← ENat.natCast_inj, natCast_degree_eq, eDegree_eq_encard_add_encard]
  simp [G.finite_setOf_isLoopAt.cast_ncard_eq, G.finite_setOf_isNonloopAt.cast_ncard_eq]

lemma incEdges_eq_isLoopAt_union_isNonloopAt :
    E(G, y) = {e | G.IsLoopAt e y} ∪ {e | G.IsNonloopAt e y} := by
  simp +contextual only [Set.ext_iff, mem_incEdges_iff, inc_iff_isLoopAt_or_isNonloopAt, mem_union,
    mem_ofPred_eq, implies_true]

lemma encard_adj_le_encard_inc : N(G, x).encard ≤ E(G, x).encard :=
  Function.Embedding.encard_le ⟨G.adjIncFun x, G.adjIncFun_injective x⟩

lemma encard_inc_le_eDegree : E(G, x).encard ≤ G.eDegree x := by
  rw [eDegree_eq_encard_add_encard, incEdges_eq_isLoopAt_union_isNonloopAt,
    encard_union_eq disjoint_isLoopAt_isNonLoopAt]
  basify; omega

lemma eDegree_eq_encard_inc [G.Loopless] : G.eDegree x = E(G, x).encard := by
  simp [eDegree_eq_encard_add_encard, not_isLoopAt, isNonloopAt_iff_inc_not_isLoopAt, IncEdges]

lemma degree_eq_ncard_inc [G.Loopless] : G.degree x = E(G, x).ncard := by
  simp [degree, eDegree_eq_encard_inc, ncard]

lemma eDegree_eq_encard_adj [G.Simple] : G.eDegree x = N(G, x).encard := by
  simp only [eDegree_eq_encard_inc, encard, ← ENat.card_congr (G.incAdjEquiv x)]

lemma degree_eq_ncard_adj [G.Simple] : G.degree x = N(G, x).ncard := by
  rw [degree, eDegree_eq_encard_adj, ncard]

lemma locallyFinite_of_eDegree_ne_top (hG : ∀ x, G.eDegree x ≠ ⊤) : G.LocallyFinite := by
  contrapose! hG
  obtain ⟨x, hx⟩ := by simpa only [locallyFinite_iff, not_forall, Set.not_finite] using hG
  use x
  rw [eq_top_iff]
  convert ← G.encard_setOf_inc_le_eDegree x
  simpa

lemma forall_eDegree_ne_top_iff : (∀ x, G.eDegree x ≠ ⊤) ↔ G.LocallyFinite :=
  ⟨locallyFinite_of_eDegree_ne_top, fun _ _ ↦ eDegree_ne_top⟩

lemma exists_eDegree_eq_top_iff : (∃ x, G.eDegree x = ⊤) ↔ ¬ G.LocallyFinite := by
  simpa using forall_eDegree_ne_top_iff.not

@[simp]
lemma natCast_degree_eq_iff (G : Graph α β) (v : α) :
    (G.degree v : ℕ∞) = G.eDegree v ↔ E(G, v).Finite := by
  rw [degree, ENat.natCast_toNat_eq_self, ← lt_top_iff_ne_top, eDegree_eq_encard_add_encard,
    incEdges_eq_isLoopAt_union_isNonloopAt]
  simp [lt_top_iff_ne_top]


/-! ### Subgraphs -/

lemma incFun_eq_of_le (hle : H ≤ G) (he : e ∈ E(H)) : H.incFun e x = G.incFun e x := by
  by_cases hex : H.Inc e x
  · obtain hl | hnl := hex.isLoopAt_or_isNonloopAt
    · rw [(hl.of_le hle).incFun_eq_two, hl.incFun_eq_two]
    rw [(hnl.of_le hle).incFun_eq_one, hnl.incFun_eq_one]
  rw [incFun_vertex_eq_zero_iff.2 hex, incFun_vertex_eq_zero_iff.2]
  contrapose hex
  obtain ⟨y, hey⟩ := hex
  exact (hey.of_le_of_mem hle he).inc_left

lemma incFun_mono (hle : H ≤ G) (e : β) (x : α) : H.incFun e x ≤ G.incFun e x := by
  by_cases he : e ∈ E(H)
  · rw [incFun_eq_of_le hle he]
  simp [incFun_eq_zero_of_notMem he]

lemma eDegree_mono (hle : H ≤ G) (x : α) : H.eDegree x ≤ G.eDegree x :=
  tsum_le_tsum fun e ↦ by simp [incFun_mono hle]

lemma degree_mono [hG : G.LocallyFinite] (hle : H ≤ G) (x : α) : H.degree x ≤ G.degree x := by
  have := hG.mono hle
  rw [← ENat.natCast_le_natCast, natCast_degree_eq, natCast_degree_eq]
  exact eDegree_mono hle x

lemma IsClosedSubgraph.eDegree_eq (h : H ≤c G) (hx : x ∈ V(H)) : H.eDegree x = G.eDegree x := by
  simp_rw [eDegree_eq_encard_add_encard, ← isLink_self_iff, IsNonloopAt, h.isLink_congr hx]

lemma IsClosedSubgraph.degree_eq (h : H ≤c G) (hx : x ∈ V(H)) : H.degree x = G.degree x := by
  rw [Graph.degree, h.eDegree_eq hx, Graph.degree]

lemma incEdges_of_degree [G.LocallyFinite] (hle : H ≤ G) (h : H.degree x = G.degree x) :
    E(H, x) = E(G, x) := by
  have : H.LocallyFinite := ‹G.LocallyFinite›.mono hle
  have hl : {e | H.IsLoopAt e x} ⊆ {e | G.IsLoopAt e x} := fun _ he ↦ he.of_le hle
  have hnl : {e | H.IsNonloopAt e x} ⊆ {e | G.IsNonloopAt e x} := fun _ he ↦ he.of_le hle
  have hlfin : Finite ↑{e | G.IsLoopAt e x} := G.finite_setOf_isLoopAt
  have hnlfin : Finite ↑{e | G.IsNonloopAt e x} := G.finite_setOf_isNonloopAt
  refine subset_antisymm (incEdges_mono hle x) ?_
  rw [incEdges_eq_isLoopAt_union_isNonloopAt, incEdges_eq_isLoopAt_union_isNonloopAt]
  rw [degree_eq_ncard_add_ncard, degree_eq_ncard_add_ncard, add_eq_add_iff_eq_and_eq] at h
  obtain ⟨hlcd, hnlcd⟩ := h
  simp only [mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at hlcd
  rw [eq_of_subset_of_ncard_le hl hlcd.ge,
    eq_of_subset_of_ncard_le hnl hnlcd.ge]
  · simp only [Nat.ofNat_pos, mul_le_mul_iff_right₀]
    exact ncard_le_ncard hl hlfin
  · exact ncard_le_ncard hnl hnlfin

/-! ### Isolated vertices -/

lemma Isolated.eDegree (h : G.Isolated x) : G.eDegree x = 0 := by
  simp [eDegree_eq_tsum_mem, h.not_inc]

@[simp ←]
lemma isolated_iff_eDegree (hx : x ∈ V(G)) : G.Isolated x ↔ G.eDegree x = 0 := by
  simp [isolated_iff, hx, eDegree_eq_tsum_mem]

lemma Isolated.degree (h : G.Isolated x) : G.degree x = 0 := by
  rw [Graph.degree, h.eDegree, ENat.toNat_zero]

@[simp ←]
lemma isolated_iff_degree [G.LocallyFinite] (hx : x ∈ V(G)) : G.Isolated x ↔ G.degree x = 0 := by
  rw [← ENat.natCast_inj, natCast_degree_eq, isolated_iff_eDegree hx, Nat.cast_zero]


/-! ### Leaves -/

lemma IsPendant.eDegree (h : G.IsPendant e x) : G.eDegree x = 1 := by
  have hrw : {e | G.IsNonloopAt e x} = {e} := by
    simp +contextual only [Set.ext_iff, mem_ofPred_eq, mem_singleton_iff, iff_def, h.isNonloopAt,
      implies_true, and_true]
    exact fun f hf ↦ h.edge_unique hf.inc
  simp [eDegree_eq_encard_add_encard, h.not_isLoopAt, hrw]


lemma Inc.isPendant_of_eDegree_le_one (h : G.Inc e x) (hdeg : G.eDegree x ≤ 1) :
    G.IsPendant e x := by
  replace hdeg := hdeg.antisymm h.one_le_eDegree
  have hnl : ∀ f, ¬ G.IsLoopAt f x := fun f hf ↦ by
    have := hf.two_le_eDegree.trans_eq hdeg
    enat_to_nat
    lia
  refine ⟨h.isLoopAt_or_isNonloopAt.elim (fun h ↦ (hnl _ h).elim) id, fun f hf ↦ ?_⟩
  rw [inc_iff_isLoopAt_or_isNonloopAt, or_iff_right (hnl _)] at h hf
  rw [eDegree_eq_encard_add_encard] at hdeg
  have hss := encard_le_one_iff_subsingleton.1 <| le_add_self.trans hdeg.le
  exact hss hf h

lemma Inc.isPendant_of_degree_eq_one (h : G.Inc e x) (hdeg : G.degree x = 1) : G.IsPendant e x := by
  refine h.isPendant_of_eDegree_le_one ?_
  simp only [degree, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one] at hdeg
  exact hdeg.le

lemma Inc.isPendant_of_degree_le_one [G.LocallyFinite] (h : G.Inc e x) (hdeg : G.degree x ≤ 1) :
    G.IsPendant e x :=
  h.isPendant_of_eDegree_le_one <| by rwa [← natCast_degree_eq, Nat.cast_le_one]

lemma IsPendant.edgeSet_delete_vertex_eq (h : G.IsPendant e x) : E(G - {x}) = E(G) \ {e} := by
  ext f
  simp only [edgeSet_deleteVerts, mem_singleton_iff, mem_ofPred_eq, mem_sdiff]
  refine ⟨fun ⟨z, y, h'⟩ ↦ ⟨h'.1.edge_mem, ?_⟩, fun ⟨hfE, hfe⟩ ↦ ?_⟩
  · rintro rfl
    cases h.isNonloopAt.inc.eq_or_eq_of_isLink h'.1 <;> simp_all
  obtain ⟨y, hyx, hy⟩ := h.isNonloopAt
  obtain ⟨z, w, hzw⟩ := exists_isLink_of_mem_edgeSet hfE
  refine ⟨z, w, hzw, fun h_eq ↦ hfe ?_, fun h_eq ↦ hfe ?_⟩
  · exact h.edge_unique ((h_eq ▸ hzw).inc_left)
  exact h.edge_unique (h_eq ▸ hzw.inc_right)

lemma IsPendant.eq_addEdge (h : G.IsPendant e x) :
    ∃ y ∈ V(G), G.IsLink e x y ∧ y ≠ x ∧ e ∉ E(G - {x}) ∧ G = (G - {x}).addEdge e x y := by
  obtain ⟨y, hne, hexy⟩ := h.isNonloopAt
  refine ⟨y, hexy.right_mem, hexy, hne, ?_, ext_of_le_le le_rfl ?_ ?_ ?_⟩
  · rw [h.edgeSet_delete_vertex_eq]
    simp
  · exact Graph.union_le (by simpa) (by simp)
  · rw [vertexSet_addEdge, vertexSet_deleteVerts, ← union_singleton, union_assoc]
    simp [insert_eq_of_mem hexy.right_mem, insert_eq_of_mem hexy.left_mem]
  rw [edgeSet_addEdge, h.edgeSet_delete_vertex_eq, insert_sdiff_singleton,
    insert_eq_of_mem hexy.edge_mem]

lemma IsPendant.exists_eq_addEdge (h : G.IsPendant e x) :
    ∃ (y : α) (H : Graph α β), x ∉ V(H) ∧ y ∈ V(H) ∧ e ∉ E(H) ∧ G = H.addEdge e x y := by
  obtain ⟨y, hyV, -, hyx, -, h_eq⟩ := h.eq_addEdge
  refine ⟨y, _, by simp, by simp [hyV, hyx], ?_, h_eq⟩
  rw [h.edgeSet_delete_vertex_eq]
  simp

@[simp]
lemma eDegree_eq_one_iff : G.eDegree v = 1 ↔ G.IsLeaf v := by
  refine ⟨fun h ↦ ?_, fun ⟨e, h⟩ ↦ h.eDegree⟩
  obtain ⟨e, he⟩ | hn := em <| ∃ e, G.Inc e v
  · exact ⟨e, he.isPendant_of_eDegree_le_one h.le⟩
  simp [← eDegree_eq_zero_iff_inc, h] at hn

@[simp]
lemma degree_eq_one_iff : G.degree v = 1 ↔ G.IsLeaf v := by
  simp [← eDegree_eq_one_iff, degree]

lemma IsLeaf.eDegree (h : G.IsLeaf v) : G.eDegree v = 1 := by
  simpa

lemma IsLeaf.degree (h : G.IsLeaf v) : G.degree v = 1 := by
  simpa

end Graph
