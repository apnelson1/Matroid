module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Algebra.Ring.Parity
public import Matroid.ForMathlib.ENat
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Tactic.ENatToNat
import Matroid.ForMathlib.ENat

@[expose] public section

open Set BigOperators Function

variable {α β : Type*} {s t : Set α} {n : ℕ}

attribute [push] encard_ne_zero

attribute [gcongr] encard_le_encard

theorem Set.Finite.disjoint_of_sum_encard_le (h : (s ∪ t).Finite)
    (hle : s.encard + t.encard ≤ (s ∪ t).encard) : Disjoint s t := by
  rwa [← add_zero (encard (s ∪ t)), ← encard_union_add_encard_inter,
    ENat.add_le_add_iff_left, nonpos_iff_eq_zero, encard_eq_zero,
    ← disjoint_iff_inter_eq_empty] at hle
  rwa [encard_ne_top_iff]

theorem Set.Finite.encard_union_eq_add_encard_iff_disjoint (h : (s ∪ t).Finite) :
    s.encard + t.encard = (s ∪ t).encard ↔ Disjoint s t := by
  rw [le_antisymm_iff, and_iff_left (encard_union_le ..), iff_def,
    and_iff_right h.disjoint_of_sum_encard_le, ← encard_union_add_encard_inter]
  exact fun hdj ↦ by simp [hdj.inter_eq]

@[simp]
lemma Set.encard_insert_le_ofNat_iff {a : α} {n : ℕ} [NeZero n] :
    (insert a s).encard ≤ ofNat(n + 1) ↔ s.encard ≤ ↑n ∨ a ∈ s ∧ s.encard ≤ (n + 1) := by
  change (insert a s).encard ≤ ↑(n + 1) ↔ _
  obtain ha | ha := em (a ∈ s)
  · simp only [ha, insert_eq_of_mem, Nat.cast_add, Nat.cast_one, true_and, iff_or_self]
    exact (self_le_add_right (n : ℕ∞) 1).trans'
  simp [ha, encard_insert_of_notMem]

theorem encard_pair_le (e f : α) : encard {e, f} ≤ 2 := by simp

@[simp]
lemma encard_pair_iff (e f : α) : encard {e, f} = 2 ↔ e ≠ f := by
  refine ⟨?_, encard_pair⟩
  rintro h rfl
  simp only [mem_singleton_iff, insert_eq_of_mem, encard_singleton] at h
  enat_to_nat; lia

lemma encard_triple_le (e f g : α) : encard {e, f, g} ≤ 3 := by simp


lemma two_le_encard_iff_nontrivial : 2 ≤ s.encard ↔ s.Nontrivial := by
  rw [← s.one_lt_encard_iff_nontrivial, ← one_add_one_eq_two, ENat.add_one_le_iff (by simp)]

@[grind →]
alias ⟨_, Set.Nonempty.one_le_encard⟩ := Set.one_le_encard_iff_nonempty

@[grind →]
alias ⟨_, Set.Nontrivial.two_le_encard⟩ := two_le_encard_iff_nontrivial

@[grind →]
alias ⟨_, Set.Subsingleton.encard_le_one⟩ := Set.encard_le_one_iff_subsingleton

lemma encard_le_encard_sdiff_singleton_add_one (s : Set α) x : s.encard ≤ (s \ {x}).encard + 1 := by
  grw [← encard_singleton x, ← encard_union_le, sdiff_union_self, ← subset_union_left]

lemma encard_add_one_le_of_ssubset (hst : s ⊂ t) : s.encard + 1 ≤ t.encard := by
  obtain ⟨x, hxt, hxs⟩ := exists_of_ssubset hst
  grw [← encard_sdiff_singleton_add_one hxt, ENat.add_le_add_iff_right (by simp)]
  exact encard_le_encard (by grind)

lemma succ_le_encard_iff {n : ℕ∞} : (n + 1) ≤ s.encard ↔ ∃ x ∈ s, n ≤ (s \ {x}).encard := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hn⟩ ↦ ?_⟩
  · obtain ⟨t, hts⟩ := one_le_encard_iff_nonempty.mp (le_trans (by simp) h)
    use t, hts
    rw [← add_le_add_iff_left_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)]
    exact encard_sdiff_singleton_add_one hts ▸ h
  rwa [← encard_sdiff_singleton_add_one hx, add_le_add_iff_left_of_ne_top (by simp)]

theorem Set.Infinite.exists_finite_subset_encard_gt (hs : s.Infinite) (b : ℕ) :
    ∃ t ⊆ s, b < t.encard ∧ t.Finite := by
  obtain ⟨t, hts, hcard⟩ := hs.exists_subset_card_eq (b + 1)
  refine ⟨t, by simpa, ?_⟩
  rw [encard_coe_eq_coe_finsetCard, hcard, and_iff_left (by simp), ENat.natCast_lt_natCast]
  lia

/-- a version of `Set.Infinite.exists_finite_subset_encard_gt` with `b` of type `ℕ∞`-/
theorem Set.Infinite.exists_finite_subset_encard_gt' (hs : s.Infinite) {b : ℕ∞} (hb : b ≠ ⊤) :
    ∃ t ⊆ s, b < t.encard ∧ t.Finite := by
  lift b to ℕ using hb
  exact hs.exists_finite_subset_encard_gt b

theorem Set.coe_le_encard_iff : n ≤ s.encard ↔ (s.Finite → n ≤ s.ncard) := by
  obtain (hfin | hinf) := s.finite_or_infinite
  · rw [← hfin.cast_ncard_eq, iff_true_intro hfin, ENat.natCast_le_natCast, true_imp_iff]
  rw [hinf.encard_eq, iff_true_intro le_top, true_iff, iff_false_intro hinf, false_imp_iff]
  trivial

theorem Set.encard_le_cast_iff {n : ℕ} :
    s.encard ≤ n ↔ ∃ t : Finset α, (t : Set α) = s ∧ t.card ≤ n := by
  rw [encard_le_coe_iff_finite_ncard_le]
  refine ⟨fun h ↦ ⟨h.1.toFinset, by simp, ?_⟩, ?_⟩
  · rw [ncard_eq_toFinset_card _ h.1] at h
    exact h.2
  rintro ⟨t, rfl, ht⟩
  simpa

@[deprecated Set.finite_of_encard_eq_coe +typeChanged (since := "2026-11-24")]
lemma finite_of_encard_eq_ofNat {n : ℕ} [n.AtLeastTwo] (h : s.encard = ofNat(n)) : s.Finite :=
  finite_of_encard_eq_coe h

@[deprecated Set.finite_of_encard_le_coe +typeChanged (since := "2026-11-24")]
lemma finite_of_encard_le_ofNat {n : ℕ} [n.AtLeastTwo] (h : s.encard ≤ ofNat(n)) : s.Finite :=
  finite_of_encard_le_coe h

@[deprecated Set.finite_of_encard_eq_coe +typeChanged (since := "2026-11-24")]
lemma finite_of_encard_eq_one (h : s.encard = 1) : s.Finite :=
  finite_of_encard_eq_coe h

theorem Equiv.encard_univ_eq (e : α ≃ β) : encard (univ : Set α) = encard (univ : Set β) := by
  rw [encard_univ, encard_univ, ENat.card_congr e]

@[deprecated (since := "2026-11-22")]
alias Equiv.encard_eq := Set.encard_congr

theorem Fin.nonempty_embedding_iff_le_encard : Nonempty (Fin n ↪ s) ↔ n ≤ s.encard := by
  refine ⟨fun ⟨i⟩ ↦ ?_, fun h ↦ ?_⟩
  · convert ((Equiv.Set.univ (Fin n)).toEmbedding.trans i).encard_le
    simp [encard_univ]
  obtain ⟨t, hts, hcard⟩ := exists_subset_encard_eq h
  have ht : t.Finite := finite_of_encard_eq_coe hcard
  rw [← ht.cast_ncard_eq, ENat.natCast_inj, ncard_eq_toFinset_card t ht] at hcard
  refine ⟨(Finset.equivFinOfCardEq hcard).symm.toEmbedding.trans ?_ ⟩
  simp only [Finite.mem_toFinset]
  exact embeddingOfSubset t s hts

@[simp] theorem encard_univ_fin (a : ℕ) : (univ : Set (Fin a)).encard = a := by
  simp [encard_eq_coe_toFinset_card]

theorem Fin.nonempty_equiv_iff_encard_eq : Nonempty (s ≃ Fin n) ↔ s.encard = n := by
  refine ⟨fun ⟨e⟩ ↦ by simpa using ENat.card_congr e, fun h ↦ ?_⟩
  have _ := Finite.fintype (finite_of_encard_eq_coe h).to_subtype
  refine ⟨Fintype.equivFinOfCardEq <| ?_⟩
  rwa [encard_eq_coe_toFinset_card, ENat.natCast_inj, toFinset_card] at h

@[simp] theorem ENat.card_option (α : Type*) : ENat.card (Option α) = ENat.card α + 1 := by
  obtain hα | hα := finite_or_infinite α
  · have _ := Fintype.ofFinite α
    simp
  simp

theorem Set.encard_biUnion {ι : Type*} {s : ι → Set α} {t : Finset ι}
    (ht : (t : Set ι).PairwiseDisjoint s) : encard (⋃ i ∈ t, s i) = ∑ i ∈ t, encard (s i) := by
  classical
  induction t using Finset.induction with | empty => simp | insert x t₀ hx IH
  rw [Finset.set_biUnion_insert, encard_union_eq, Finset.sum_insert hx, IH (ht.subset (by simp))]
  simp only [disjoint_iUnion_right]
  exact fun i hi ↦ ht (by simp) (by simp [hi]) (by rintro rfl; contradiction)

theorem Set.encard_iUnion {ι : Type*} [Fintype ι] (s : ι → Set α) (hs : Pairwise (Disjoint on s)) :
    encard (⋃ i, s i) = ∑ i, encard (s i) := by
  convert encard_biUnion (s := s) (t := Finset.univ)
  simp [show univ.PairwiseDisjoint s by rwa [← pairwise_univ] at hs]

theorem Set.encard_biUnion_le {ι : Type*} (I : Finset ι) (s : ι → Set α) :
    encard (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, encard (s i) := by
  classical
  induction I using Finset.induction_on with | empty => simp | insert x J hx IH
  rw [J.set_biUnion_insert, Finset.sum_insert hx]
  exact (encard_union_le _ _).trans <| add_le_add_right IH _

theorem encard_iUnion_le {ι : Type*} [Fintype ι] (s : ι → Set α) :
    encard (⋃ i : ι, s i) ≤ ∑ i, encard (s i) := by
  simpa using encard_biUnion_le Finset.univ s

theorem Finset.pairwiseDisjoint_of_sum_encard_le_encard_biUnion {ι : Type*} {I : Finset ι}
    {s : ι → Set α} (hfin : ∀ i ∈ I, (s i).Finite)
    (hsum : ∑ i ∈ I, encard (s i) ≤ encard (⋃ i ∈ I, s i)) : (I : Set ι).PairwiseDisjoint s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x J hx IH =>
  have hmono (K) (hK : K ⊆ insert x J) : ∑ i ∈ K, (s i).encard ≤ (⋃ i ∈ K, (s i)).encard := by
    rw [← Finset.sdiff_union_of_subset hK, Finset.sum_union Finset.sdiff_disjoint,
      Finset.set_biUnion_union] at hsum
    replace hsum := (hsum.trans (encard_union_le _ _)).trans
      (add_le_add_left (encard_biUnion_le _ s) _)
    exact WithTop.le_of_add_le_add_left
      (WithTop.sum_ne_top.2 <| fun i hi ↦ (hfin i (Finset.mem_sdiff.1 hi).1).encard_lt_top.ne) hsum
  rw [PairwiseDisjoint, Finset.coe_insert, pairwise_insert_of_symm_of_notMem (by simpa),
    ← PairwiseDisjoint, and_iff_right (IH _ (hmono _ (by simp)))]
  · simp_rw [Function.onFun, Finset.mem_coe]
    refine fun b hbJ ↦ Finite.disjoint_of_sum_encard_le ?_ <|
    by simpa [Finset.sum_pair (show x ≠ b by rintro rfl; contradiction)] using
      hmono {x,b} (by simp [Finset.insert_subset_iff, hbJ])
    exact ((hfin x (by simp)).union (hfin b (by simp [hbJ])))
  exact fun i hi ↦ hfin i (by simp [hi])

theorem pairwiseDisjoint_of_sum_encard_le_encard_iUnion {ι : Type*} [Fintype ι]
    {s : ι → Set α} (hfin : ∀ i, (s i).Finite) (hsum : ∑ i, encard (s i) ≤ encard (⋃ i, s i)) :
    Pairwise (Disjoint on s) := by
  rw [← pairwise_univ, ← Finset.coe_univ]
  exact Finset.pairwiseDisjoint_of_sum_encard_le_encard_biUnion (fun i _ ↦ hfin i) (by simpa)

theorem encard_biUnion_eq_sum_iff_pairwiseDisjoint {ι : Type*} {u : Finset ι}
    {s : ι → Set α} (hs : ∀ i ∈ u, (s i).Finite) :
    encard (⋃ i ∈ u, s i) = ∑ i ∈ u, encard (s i) ↔ (u : Set ι).PairwiseDisjoint s :=
  ⟨fun h ↦ u.pairwiseDisjoint_of_sum_encard_le_encard_biUnion hs h.symm.le, encard_biUnion⟩

theorem encard_iUnion_eq_sum_iff_pairwiseDisjoint {ι : Type*} [Fintype ι] {s : ι → Set α}
    (hfin : ∀ i, (s i).Finite) :
    encard (⋃ i, s i) = ∑ i, encard (s i) ↔ Pairwise (Disjoint on s) :=
  ⟨fun h ↦ pairwiseDisjoint_of_sum_encard_le_encard_iUnion hfin h.symm.le, encard_iUnion s⟩

theorem Set.Finite.encard_le_iff_nonempty_embedding {s : Set α} {t : Set β} (hs : s.Finite) :
    s.encard ≤ t.encard ↔ Nonempty (s ↪ t) := by
  cases isEmpty_or_nonempty β
  · simp only [t.eq_empty_of_isEmpty, encard_empty, nonpos_iff_eq_zero, encard_eq_zero]
    constructor; rintro rfl; exact ⟨Embedding.ofIsEmpty⟩
    rintro ⟨e⟩
    exact isEmpty_coe_sort.1 e.toFun.isEmpty
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ e.encard_le⟩
  obtain ⟨f, hst, hf⟩ := hs.exists_injOn_of_encard_le h
  exact ⟨codRestrict (s.domRestrict f) t (fun x ↦ by aesop), hf.injective.codRestrict _⟩

theorem Set.Finite.encard_le_iff_nonempty_embedding' {s : Set α} {t : Set β} (ht : t.Finite) :
    s.encard ≤ t.encard ↔ Nonempty (s ↪ t) := by
  obtain (hs | hs) := s.finite_or_infinite
  · exact hs.encard_le_iff_nonempty_embedding
  rw [hs.encard_eq, top_le_iff, encard_eq_top_iff, Set.Infinite, iff_true_intro ht,
    not_true, false_iff]
  rintro ⟨e⟩
  have hle := e.encard_le
  rw [hs.encard_eq, top_le_iff, encard_eq_top_iff] at hle
  exact hle ht

@[simp]
lemma finsum_mem_const {M : Type*} [AddCommMonoid M] (s : Set α) (a : M) :
    ∑ᶠ x ∈ s, a = s.ncard • a := by
  obtain hs | hs := s.finite_or_infinite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, ncard_eq_toFinset_card _ hs]
  obtain rfl | hne := eq_or_ne a 0
  · simp
  rw [hs.ncard, finsum_mem_eq_zero_of_infinite (by simpa [Function.support, hne]), zero_smul]

lemma finsum_one (s : Set α) : ∑ᶠ x ∈ s, 1 = s.ncard := by
  simp
  -- obtain hs | hs := s.finite_or_infinite
  -- · rw [finsum_mem_eq_finite_toFinset_sum _ hs, ncard_eq_toFinset_card _ hs]
  --   simp
  -- rw [hs.ncard, finsum_mem_eq_zero_of_infinite (by simpa [Function.support])]

lemma ENat.card_coe_setOf_ne (a : α) : ENat.card {i | i ≠ a} = ENat.card α - 1 := by
  rw [← encard_univ α, ENat.card_coe_set_eq, ← encard_sdiff_singleton_of_mem (mem_univ a)]
  convert rfl using 2
  ext
  simp

lemma List.encard_toSet_le (L : List α) : {x | x ∈ L}.encard ≤ L.length := by
  classical
  have hle := ENat.natCast_le_natCast.2 L.toFinset_card_le
  rwa [← encard_coe_eq_coe_finsetCard, coe_toFinset] at hle

lemma List.Nodup.encard_toSet_eq {L : List α} (hL : L.Nodup) : {x | x ∈ L}.encard = L.length := by
  classical
  have h_eq := L.card_toFinset
  rwa [hL.dedup, ← ENat.natCast_inj, ← encard_coe_eq_coe_finsetCard, coe_toFinset] at h_eq

lemma Set.eq_of_encard_le_two_of_mem_of_mem {x y} (hs : s.encard ≤ 2) (hxs : x ∈ s) (hys : y ∈ s)
    (hxy : x ≠ y) : s = {x, y} := by
  rw [← encard_pair hxy] at hs
  refine (Finite.eq_of_subset_of_encard_le' ?_ (by grind) hs).symm
  grw [← encard_lt_top_iff, hs]
  simp

lemma Set.exists_eq_of_encard_eq_two_of_mem {x} (hs : s.encard = 2) (hxs : x ∈ s) :
    ∃ y ≠ x, s = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.1 hs
  obtain rfl | rfl : x = a ∨ x = b := by simpa using hxs
  · grind
  use a; grind

-- for mathlib
lemma Set.exists_eq_of_encard_eq_three_of_mem {x}
    (hs : s.encard = 3) (hxs : x ∈ s) : ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ s = {x, y, z} := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := encard_eq_three.1 hs
  obtain rfl | rfl | rfl := by simpa using hxs
  · use b, c; grind
  · use a, c; grind
  use a, b; grind

-- for mathlib
lemma Set.exists_eq_of_encard_eq_three_of_mem_of_mem {x y}
    (hs : s.encard = 3) (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ s = {x,y,z} := by
  obtain ⟨a, b, hax, hbc, hab, rfl⟩ := s.exists_eq_of_encard_eq_three_of_mem hs hxs
  obtain rfl | rfl : y = a ∨ y = b := by simpa [hxy.symm] using hys
  · use b, hbc, hab.symm
  use a, hax, hab, by grind

lemma Set.eq_of_encard_le_three_of_mem_of_mem_of_mem {x y z} (hs : s.encard ≤ 3) (hxs : x ∈ s)
    (hys : y ∈ s) (hzs : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : s = {x, y, z} := by
  rw [show (3 : ℕ∞) = 2 + 1 from rfl, ← encard_pair hyz,
    ← encard_insert_of_notMem (a := x) (by grind)] at hs
  refine Eq.symm <| Finite.eq_of_subset_of_encard_le' ?_ (by grind) hs
  grw [← encard_lt_top_iff, hs]
  simp

lemma nonempty_of_ofNat_le_encard [n.AtLeastTwo] (hs : ofNat(n) ≤ s.encard) : s.Nonempty := by
  grw [← one_le_encard_iff_nonempty, ← hs]
  simp

lemma exists_of_encard_add_encard_eq_one (h : s.encard + t.encard = 1) :
    ∃ x, (s = ∅ ∧ t = {x}) ∨ (s = {x} ∧ t = ∅) := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · rw [encard_empty, zero_add, encard_eq_one] at h
    obtain ⟨x, rfl⟩ := h
    simp
  obtain ⟨hs0, rfl⟩ : s ⊆ {x} ∧ t = ∅ := by
    simpa [← encard_sdiff_singleton_add_one hx, add_right_comm _ 1 t.encard, sdiff_eq_empty] using h
  exact ⟨x, .inr ⟨hs0.antisymm (by simpa), rfl⟩⟩

lemma exists_of_encard_add_encard_eq_two (h : s.encard + t.encard = 2) (hdj : Disjoint s t) :
    ∃ x y, x ≠ y ∧ ((s = ∅ ∧ t = {x, y}) ∨ (s = {x} ∧ t = {y}) ∨ (s = {x, y} ∧ t = ∅)) := by
  obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
  · rw [encard_empty, add_zero, encard_eq_two] at h
    grind
  rw [← encard_sdiff_singleton_add_one hx, ← add_assoc, ← one_add_one_eq_two,
    ENat.add_one_eq_add_one_iff] at h
  obtain ⟨y, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩ := exists_of_encard_add_encard_eq_one h
  · obtain rfl : t = {x, y} := by grind
    grind
  obtain rfl : t = {x} := by grind [sdiff_eq_empty]
  use y, x; grind

lemma exists_of_encard_add_encard_eq_three (h : s.encard + t.encard = 3) (hdj : Disjoint s t) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ((s = ∅ ∧ t = {x, y, z}) ∨ (s = {x} ∧ t = {y, z}) ∨ (s = {x, y} ∧ t = {z})
      ∨ (s = {x, y, z} ∧ t = ∅)) := by
  obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
  · rw [encard_empty, add_zero, encard_eq_three] at h
    grind
  rw [← encard_sdiff_singleton_add_one hx, ← add_assoc, show (3 : ℕ∞) = 2 + 1 from rfl,
    ENat.add_one_inj] at h
  obtain ⟨y, z, hyz, ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩ :=
    exists_of_encard_add_encard_eq_two h (by grind)
  · obtain rfl : t = {x, y, z} := by grind
    grind
  · obtain rfl : t = {x, z} := by grind
    use y, x, z; grind
  obtain rfl : t = {x} := by grind [sdiff_eq_empty]
  use z, y, x; grind [-disjoint_comm]

@[simp]
lemma ENat.encard_Iio (n : ℕ∞) : (Set.Iio n).encard = n := by
  cases n using ENat.recTopCoe with
  | top =>
    simp only [encard_eq_top_iff]
    exact (infinite_univ.image Nat.cast_injective.injOn).mono <| by simp [subset_def]
  | coe n =>
    nth_rw 2 [← ENat.natCast_inj.2 <| Nat.card_Iio n]
    rw [← encard_coe_eq_coe_finsetCard, ← Nat.cast_injective.encard_image (β := ℕ∞)]
    convert rfl
    ext i
    cases i with simp

@[simp]
lemma ENat.encard_Iic (n : ℕ∞) : (Set.Iic n).encard = n + 1 := by
  rw [← insert_Iio, encard_insert_of_notMem (by simp), ENat.encard_Iio]

@[simp]
lemma Nat.encard_Iio (n : ℕ) : (Set.Iio n).encard = n := by
  nth_rw 2 [← Nat.card_Iio n]
  rw [← encard_coe_eq_coe_finsetCard]
  simp

@[simp]
lemma Nat.encard_Iic (n : ℕ) : (Set.Iic n).encard = n + 1 := by
  rw [← insert_Iio, encard_insert_of_notMem (by simp), encard_Iio]

theorem Set.even_ncard_union {A B : Set α} (hAB : Disjoint A B)
    (hA : Even A.ncard) (hB : Even B.ncard) : Even (A ∪ B).ncard := by
  rcases (A ∪ B).finite_or_infinite with hfin | hinf
  · rw [ncard_union_eq hAB (hfin.subset subset_union_left) (hfin.subset subset_union_right)]
    exact hA.add hB
  · simp [hinf.ncard]

open scoped symmDiff in
theorem Set.odd_ncard_symmDiff {α : Type*} {A B : Set α} (ha : A.Finite) (hb : B.Finite) :
    Odd (A ∆ B).ncard ↔ (Odd A.ncard ∧ ¬ Odd B.ncard) ∨ (Odd B.ncard ∧ ¬ Odd A.ncard) := by
  rw [symmDiff_def, ncard_union_eq (disjoint_sdiff_left.mono_right sdiff_subset) ha.sdiff hb.sdiff]
  have h₁ := ncard_inter_add_ncard_sdiff_eq_ncard A B ha
  have h₂ := inter_comm B A ▸ ncard_inter_add_ncard_sdiff_eq_ncard B A hb
  grind
