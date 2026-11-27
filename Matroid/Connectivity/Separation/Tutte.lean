module

public import Matroid.Connectivity.Separation.Abstract

import Matroid.Connectivity.Separation.Minor
import Matroid.Constructions.Small
import Matroid.ForMathlib.Card
import Matroid.ForMathlib.Data.Set.Subsingleton
import Matroid.ForMathlib.Matroid.Circuit
import Matroid.ForMathlib.Tactic.ENatToNat

@[expose] public section

open Set Matroid.Separation Function

variable {α : Type*} {M N : Matroid α} {j k : ℕ∞} {d k : ℕ∞} {A X Y : Set α} {P : M.Separation}
  {i : Bool}

namespace Matroid

variable {dg dg' dg_l dg_r : Bool → Matroid α → Set α → Prop}


lemma SeqConnected.exists_encard_le {f} (h : M.SeqConnected Matroid.tutteWeight f)
    (P : M.Separation) : ∃ i, (P i).encard ≤ P.eConn + f P.eConn := by
  obtain ⟨i, hi⟩ := h.exists P
  exact ⟨i, by grw [← M.eConn_add_tutteWeight_eq, hi, P.eConn_eq]⟩

lemma seqConnected_tutteWeight_iff {f} (hf : f ⊤ = ⊤) :
    M.SeqConnected Matroid.tutteWeight f ↔
    ∀ (P : M.Separation), ∃ i, (P i).encard ≤ P.eConn + f P.eConn := by
  refine ⟨SeqConnected.exists_encard_le, fun h P ↦ (?_ : ∃ i, M.tutteWeight (P i) ≤ f P.eConn)⟩
  obtain ⟨i, hi⟩ := h P
  obtain htop | htop := eq_or_ne P.eConn ⊤
  · simp [htop, hf]
  exact ⟨i, by rwa [← ENat.add_le_add_iff_left htop, ← P.eConn_eq i,
    M.eConn_add_tutteWeight_eq, P.eConn_eq]⟩

namespace Separation

abbrev IsTutteSeparation (P : M.Separation) := IsPredSeparation (fun _ ↦ TutteDegen) P

lemma isTutteSeparation_iff_forall : P.IsTutteSeparation ↔ ∀ i, M.Dep (P i) ∨ M.Codep (P i) := by
  simp_rw [IsTutteSeparation, IsPredSeparation, tutteDegen_iff, Classical.not_and_iff_not_or_not]
  simp

lemma isTutteSeparation_iff_forall' : P.IsTutteSeparation ↔ ∀ i, M.Indep (P i) → M.Codep (P i) := by
  simp_rw [isTutteSeparation_iff_forall, or_iff_not_imp_left, P.not_dep_iff]

lemma isTutteSeparation_iff (i : Bool) :
    P.IsTutteSeparation ↔ (M.Dep (P i) ∨ M.Codep (P i)) ∧ (M.Dep (P !i) ∨ M.Codep (P !i)) := by
  simp_rw [isTutteSeparation_iff_forall, i.forall_bool']

lemma isTutteSeparation_iff' (i : Bool) : P.IsTutteSeparation ↔
    (M.Dep (P i) ∨ M.Nonspanning (P !i)) ∧ (M.Dep (P !i) ∨ M.Nonspanning (P i)) := by
  rw [isTutteSeparation_iff i, nonspanning_not_iff, ← codep_not_iff]

@[simp]
lemma isTutteSeparation_dual_iff : (P.induce M✶).IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_dual_iff <| by simp

alias ⟨IsTutteSeparation.of_dual, IsTutteSeparation.dual⟩ := isTutteSeparation_dual_iff

@[simp]
lemma isTutteSeparation_of_dual_iff {P : M✶.Separation} :
    (P.induce M).IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_ofDual_iff <| by simp

@[simp]
lemma isTutteSeparation_bDual_iff {b} :
    (P.induce (M.bDual b)).IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_bDual_iff <| by simp

lemma IsTutteSeparation.bDual (h : P.IsTutteSeparation) (b : Bool) :
    (P.induce (M.bDual b)).IsTutteSeparation := by
  simpa

@[simp]
lemma isTutteSeparation_of_bDual_iff {b} {P : (M.bDual b).Separation} :
    (P.induce M).IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_ofbDual_iff <| by simp

alias ⟨IsTutteSeparation.of_ofbDual, IsTutteSeparation.of_bDual⟩ := isTutteSeparation_of_bDual_iff

@[simp]
lemma isTutteSeparation_symm_iff : P.symm.IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_symm_iff

lemma IsTutteSeparation.symm (h : P.IsTutteSeparation) : P.symm.IsTutteSeparation :=
  IsPredSeparation.symm h

@[simp]
lemma isTutteSeparation_bSymm_iff : (P.bSymm i).IsTutteSeparation ↔ P.IsTutteSeparation := by
  cases i <;> simp

@[simp]
lemma isTutteSeparation_copy_iff (hMN : M = N) :
    (P.copy hMN).IsTutteSeparation ↔ P.IsTutteSeparation :=
  isPredSeparation_copy_iff hMN

lemma IsTutteSeparation.codep_of_indep (hP : P.IsTutteSeparation) (hi : M.Indep (P i)) :
    M.Codep (P i) := by
  contrapose hi
  rw [isTutteSeparation_iff i, or_iff_left hi] at hP
  exact hP.1.not_indep

lemma IsTutteSeparation.nonspanning_of_indep (hP : P.IsTutteSeparation) (hi : M.Indep (P i)) :
    M.Nonspanning (P !i) :=
  nonspanning_not_iff.2 (hP.codep_of_indep hi)

lemma IsTutteSeparation.dep_of_spanning (hP : P.IsTutteSeparation) (hs : M.Spanning (P i)) :
    M.Dep (P !i) := by
  simpa using hP.dual.codep_of_indep (i := !i) (by simpa using hs.compl_coindep)

lemma isTutteSeparation_iff_lt_encard (hP : P.eConn ≠ ⊤) :
    P.IsTutteSeparation ↔ ∀ i, P.eConn < (P i).encard := by
  rw [isTutteSeparation_iff_forall]
  convert Iff.rfl with i
  simp_rw [← M.eConn_add_nullity_add_nullity_dual (P i), P.eConn_eq, add_assoc]
  simp [-not_and, Classical.not_and_iff_not_or_not, hP]

lemma isTutteSeparation_iff_add_one_le_encard (hP : P.eConn ≠ ⊤) :
    P.IsTutteSeparation ↔ ∀ i, P.eConn + 1 ≤ (P i).encard := by
  convert isTutteSeparation_iff_lt_encard hP using 2 with i
  rw [ENat.add_one_le_iff hP]

lemma isTutteSeparation_of_lt_encard (h : ∀ i, P.eConn < (P i).encard) : P.IsTutteSeparation := by
  have hP : P.eConn ≠ ⊤ := by
    specialize h true
    basify
  rw [isTutteSeparation_iff_add_one_le_encard hP]
  exact fun i ↦ Order.add_one_le_of_lt (h i)

lemma isTutteSeparation_iff_nullity :
    P.IsTutteSeparation ↔ ∀ i, 1 ≤ M.nullity (P i) + M✶.nullity (P i) := by
  simp only [Order.one_le_iff_ne_zero, ne_eq, add_eq_zero, nullity_eq_zero,
    Classical.not_and_iff_not_or_not, Separation.subset_ground, not_indep_iff,
    isTutteSeparation_iff_forall, Codep]
  exact forall_congr' fun i ↦ or_congr_right <|
    (not_indep_iff (by simp [dual_ground, P.subset_ground])).symm

lemma not_isTutteSeparation_iff_exists :
    ¬ P.IsTutteSeparation ↔ ∃ i, M.Indep (P i) ∧ M.Coindep (P i) := by
  simp_rw [isTutteSeparation_iff_forall, not_forall, not_or, Separation.not_dep_iff,
    Separation.not_codep_iff]

lemma IsTutteSeparation.map {β : Type*} (hP : P.IsTutteSeparation) (f : α → β) (hf : InjOn f M.E) :
    (P.map f hf).IsTutteSeparation := by
  simp only [isTutteSeparation_iff_forall, Separation.map_apply, map_dep_iff, map_codep_iff]
  intro i
  obtain hd | hcd := isTutteSeparation_iff_forall.1 hP i <;> grind

lemma isTutteSeparation_of_encard (h : P.eConn < (P i).encard) (h' : P.eConn < (P !i).encard) :
    P.IsTutteSeparation := by
  rwa [isTutteSeparation_iff_lt_encard (fun hP ↦ by simp [hP] at h), i.forall_bool',
    and_iff_right h]

lemma IsTutteSeparation.nonempty (h : P.IsTutteSeparation) (i : Bool) : (P i).Nonempty := by
  rw [isTutteSeparation_iff i] at h
  exact h.1.elim Dep.nonempty Dep.nonempty

lemma IsTutteSeparation.ssubset_ground (h : P.IsTutteSeparation) (i : Bool) : P i ⊂ M.E := by
  refine P.subset_ground.eq_or_ssubset.elim (fun h' ↦ ?_) id
  have hne := P.compl_eq _ ▸ h.nonempty !i
  simp [h'] at hne

lemma IsTutteSeparation.exists_of_indep (h : P.IsTutteSeparation) (hi : M.Indep (P i)) :
    ∃ Q : M.Separation, Q.IsTutteSeparation ∧
      Q i ⊆ P i ∧ M.IsCocircuit (Q i) ∧ Q.eConn ≤ P.eConn := by
  obtain ⟨C, hCP, hC⟩ := (h.codep_of_indep hi).exists_isCocircuit_subset
  refine ⟨M.ofSetSep C i, ?_, ?_⟩
  · rw [isTutteSeparation_iff i, ofSetSep_apply_not, ofSetSep_apply_self,
      and_iff_right (.inr hC.codep), codep_compl_iff, ← not_spanning_iff, ← imp_iff_or_not]
    intro hCs
    obtain rfl : C = P i := hi.eq_of_spanning_subset hCs hCP
    simpa using h.dep_of_spanning hCs
  grw [← Separation.eConn_eq _ i, ofSetSep_apply_self, (hi.subset hCP).eConn_eq, ← P.eConn_eq i,
    hi.eConn_eq]
  exact ⟨hCP, hC, M✶.eRk_mono hCP⟩

lemma IsTutteSeparation.eConn_add_one_le (h : P.IsTutteSeparation) (i : Bool) :
    P.eConn + 1 ≤ (P i).encard := by
  by_cases hP : P.eConn = ⊤
  · grw [← M.eConn_le_encard, P.eConn_eq, hP, top_add]
  exact (isTutteSeparation_iff_add_one_le_encard hP).1 h i

lemma IsTutteSeparation.nontrivial (h : P.IsTutteSeparation) (hP : 1 ≤ P.eConn) (i : Bool) :
    (P i).Nontrivial := by
  grw [← two_le_encard_iff_nontrivial, ← h.eConn_add_one_le i, ← hP, one_add_one_eq_two]

lemma isTutteSeparation_iff_tutteWeight : P.IsTutteSeparation ↔ ∀ i, 0 < M.tutteWeight (P i) := by
  simp [IsTutteSeparation, isPredSeparation_iff, ← tutteWeight_eq_zero, pos_iff_ne_zero]

lemma IsTutteSeparation.tutteWeight_pos (h : P.IsTutteSeparation) (i : Bool) :
    0 < M.tutteWeight (P i) :=
  (isTutteSeparation_iff_tutteWeight.1 h) i

lemma Faithful.isTutteSeparation_of_induce (h : P.Faithful N)
    (hP : (P.induce N).IsTutteSeparation) : P.IsTutteSeparation :=
  h.isPredSeparation_of_induce isLawfulDG_tutteDegen hP

lemma Faithful.isTutteSeparation_of_delete {D : Set α} (h : P.Faithful (M ＼ D))
    (hP : (P.induce (M ＼ D)).IsTutteSeparation) : P.IsTutteSeparation :=
  h.isTutteSeparation_of_induce hP

lemma Faithful.isTutteSeparation_of_contract {C : Set α} (h : P.Faithful (M ／ C))
    (hP : (P.induce (M ／ C)).IsTutteSeparation) : P.IsTutteSeparation :=
  h.isTutteSeparation_of_induce hP

lemma Faithful.isTutteSeparation_of_remove {b} (h : P.Faithful (M.remove b X))
    (hP : (P.induce (M.remove b X)).IsTutteSeparation) : P.IsTutteSeparation :=
  h.isTutteSeparation_of_induce hP

end Separation



variable {dg dg' : Bool → ℕ∞ → Matroid α → Set α → Prop}

/-! ### Tutte Connectivity -/



-- lemma TutteDegen.delete_monotone : DeleteMonotone (α := α) TutteDegen where
--   mono_subset M X Y hY hXY := ⟨hY.1.subset hXY, hY.2.subset hXY⟩

--   mono_del M D P hD hP k := by
--     intro ⟨hi, hi'⟩
--     have := hP k
--     simp [TutteDegen, disjoint_sdiff_left, hi.diff] at this
--     apply this
--     rw [hD.delete_coindep_iff]
--     simp
--     rw [← hD.coin]
--     have := hP !k
--     simp [TutteDegen, disjoint_sdiff_left] at this

-- lemma TutteDegen.mono (h : M.TutteDegen X) (hYX : Y ⊆ X) : M.TutteDegen Y :=
--   ⟨h.1.subset hYX, h.2.subset hYX⟩

-- lemma TutteDegen.mono_delete (h : M.TutteDegen X) (hYX : Y ⊆ X) : (M ＼ Y).TutteDegen (X \ Y) :=
-- by
--   rw [TutteDegen, delete_indep_iff, and_iff_left disjoint_sdiff_left, and_iff_right (h.1.diff _),
--     coindep_def, dual_delete, (h.2.subset hYX).contract_indep_iff,
--     and_iff_right disjoint_sdiff_left]
--   exact h.2.subset <| by grind

/-- `M` is `k`-connected if the connectivity of every Tutte separation strictly exceeds `k - 2`.
The term has always been defined this way, but the difference of two is very awkward to work with;
`(k+1)`-connectedness is much more natural than `k`-connectedness.

For this reason, we use `TutteConnected (k+1)` in the API in all places except where
no convenience is lost. Vertical and Cyclic connectivities have the same issues. -/
def TutteConnected (M : Matroid α) (k : ℕ∞) := M.NumConnected TutteDegen k

instance invariant_tutteConnected {k : ℕ∞} : Invariant (fun {_} M ↦ M.TutteConnected k)
    (fun {_} M ↦ M.TutteConnected k) :=
  invariant_numConnected TutteDegen TutteDegen k

@[simp]
lemma map_tutteConnected_iff {k : ℕ∞} {β : Type*} {f : α → β} (hf : InjOn f M.E) :
    (M.map f hf).TutteConnected k ↔ M.TutteConnected k := by
  rw [iff_comm, ← eq_iff_iff]
  exact invariant_tutteConnected.map_eq hf

lemma tutteConnected_iff_numConnected_tutteWeight_eq_zero : M.TutteConnected k ↔
    M.NumConnected (fun M X ↦ M.tutteWeight X = 0) k := by
  simp [TutteConnected]

lemma not_tutteConnected_iff_exists : ¬ M.TutteConnected (k + 1) ↔
    ∃ P : M.Separation, P.eConn + 1 ≤ k ∧ P.IsTutteSeparation :=
  not_numConnected_iff_exists

-- generalize this further.
lemma not_tutteConnected_iff_exists_mem {e} (he : e ∈ M.E) (i : Bool) : ¬ M.TutteConnected (k+1) ↔
    ∃ (P : M.Separation), P.eConn + 1 ≤ k ∧ P.IsTutteSeparation ∧ e ∈ P i := by
  rw [not_tutteConnected_iff_exists]
  refine ⟨fun ⟨P, hPk, hP⟩ ↦ ?_, fun ⟨P, hPk, hP⟩ ↦ ⟨P, hPk, hP.1⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, e ∈ P j := by rwa [Bool.exists_bool, ← mem_union, P.union_eq']
  exact ⟨P.bSymm (i != j), by simpa, by simpa, by simpa⟩

lemma tutteConnected_iff_forall : M.TutteConnected (k + 1) ↔
    ∀ (P : M.Separation), P.eConn + 1 ≤ k → ¬ P.IsTutteSeparation :=
  numConnected_iff_forall

lemma tutteConnected_top_iff_forall : M.TutteConnected ⊤ ↔
    ∀ (P : M.Separation), ¬ P.IsTutteSeparation :=
  numConnected_top_iff ..

lemma TutteConnected.dual (h : M.TutteConnected k) : M✶.TutteConnected k :=
  (NumConnected.dual h).mono_degen <| by simp

lemma TutteConnected.of_dual (h : M✶.TutteConnected k) : M.TutteConnected k :=
  M.dual_dual ▸ h.dual

lemma TutteConnected.bDual (h : M.TutteConnected k) (b : Bool) : (M.bDual b).TutteConnected k := by
  cases b; exact h; exact h.dual

@[simp]
lemma tutteConnected_dual_iff : M✶.TutteConnected = M.TutteConnected := by
  ext k
  exact ⟨TutteConnected.of_dual, TutteConnected.dual⟩

@[simp]
lemma tutteConnected_bDual_iff {b} : (M.bDual b).TutteConnected k ↔ M.TutteConnected k := by
  cases b
  · simp
  simp

lemma TutteConnected.of_bDual {b} (h : (M.bDual b).TutteConnected k) : M.TutteConnected k := by
  simpa using h

lemma TutteConnected.mono (h : M.TutteConnected k) (hjk : j ≤ k) : M.TutteConnected j :=
  NumConnected.mono h hjk

@[gcongr]
lemma TutteConnected.mono'
    (hjk : j ≤ k) (h : M.TutteConnected k) : M.TutteConnected j := h.mono hjk

@[simp]
lemma tutteConnected_one (M : Matroid α) : M.TutteConnected 1 :=
  numConnected_one M _

@[simp]
lemma tutteConnected_zero (M : Matroid α) : M.TutteConnected 0 :=
  numConnected_zero M _

lemma tutteConnected_of_le_one (M : Matroid α) (hk : k ≤ 1) : M.TutteConnected k := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by enat_to_nat; omega
  · simp
  simp

lemma Separation.IsTutteSeparation.not_tutteConnected (hP : P.IsTutteSeparation) :
    ¬ M.TutteConnected (P.eConn + 1 + 1) := by
  rw [not_tutteConnected_iff_exists]
  exact ⟨P, rfl.le, hP⟩

lemma TutteConnected.not_isTutteSeparation (h : M.TutteConnected (k + 1)) (hP : P.eConn + 1 ≤ k) :
    ¬ P.IsTutteSeparation :=
  fun h' ↦ h'.not_tutteConnected <| h.mono <| add_left_mono hP

lemma TutteConnected.exists_indep_coindep (h : M.TutteConnected (k + 1)) (hP : P.eConn + 1 ≤ k) :
    ∃ i, M.Indep (P i) ∧ M.Coindep (P i) := by
  simpa only [isTutteSeparation_iff_forall, not_forall, not_or, Separation.not_dep_iff,
    Separation.not_codep_iff] using h.not_isTutteSeparation hP

lemma TutteConnected.exists_encard_eq (h : M.TutteConnected (k + 1)) (hP : P.eConn + 1 ≤ k) :
    ∃ i, (P i).encard = P.eConn :=
  (h.exists_indep_coindep hP).imp fun i hi ↦ by
    simp [← M.eConn_add_nullity_add_nullity_dual (P i), hi.1.nullity_eq, hi.2.nullity_eq]

lemma tutteConnected_iff_forall_exists_encard_le (hk : k ≠ ⊤) : M.TutteConnected (k + 1) ↔
    ∀ ⦃P : M.Separation⦄, P.eConn + 1 ≤ k → ∃ i, (P i).encard ≤ P.eConn := by
  refine ⟨fun h P hP ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h.exists_encard_eq hP
    exact ⟨i, hi.le⟩
  rw [tutteConnected_iff_forall]
  intro P hPk hP
  obtain ⟨i, hi⟩ := h hPk
  rw [isTutteSeparation_iff_lt_encard (by basify)] at hP
  exact (hP i).not_ge hi

lemma TutteConnected.encard_eq_or_encard_compl_eq (h : M.TutteConnected (k + 1))
    (hX : M.eConn X + 1 ≤ k) (hXE : X ⊆ M.E := by grind) :
    X.encard = M.eConn X ∨ (M.E \ X).encard = M.eConn X := by
  have h' := h.exists_encard_eq (P := M.ofSetSep X true) (by simpa)
  simpa [or_comm, eq_comm] using h'

lemma tutteConnected_of_subsingleton (h : M.E.Subsingleton) (k : ℕ∞) : M.TutteConnected k :=
  numConnected_of_subsingleton h _ <| by simp

lemma tutteConnected_iff_numConnected_encard (hk : k ≠ ⊤) :
    M.TutteConnected k ↔ M.NumConnected (fun M X ↦ X.encard ≤ M.eConn X) k := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one; simp
  simp_rw [tutteConnected_iff_forall_exists_encard_le (by simpa using hk),
    numConnected_iff_forall, isPredSeparation_iff, not_forall_not]
  simp

/-- A matroid is `InfinitelyConnected` if it is both finite and infinitely Tutte-connected.
All such matroids are uniform and nearly self-dual. -/
@[mk_iff]
structure InfinitelyConnected (M : Matroid α) : Prop where
  tutteConnected : M.TutteConnected ⊤
  finite : M.Finite

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma uniqueBaseOn_tutteConnected_iff {B E : Set α} :
    (uniqueBaseOn B E).TutteConnected (k + 1) ↔ E.Subsingleton ∨ k = 0 := by
  obtain hE | hE := E.subsingleton_or_nontrivial
  · simp [(uniqueBaseOn B E).tutteConnected_of_subsingleton hE, hE]
  obtain (rfl | ⟨k,rfl⟩) := k.eq_zero_or_exists_eq_add_one; simp
  refine iff_of_false (fun ht ↦ ?_) (by simp [hE.not_subsingleton])
  obtain ⟨e, he⟩ := hE.nonempty
  refine ht.not_isTutteSeparation (P := Matroid.ofSetSep _ {e} true) (by simp) ?_
  rw [isTutteSeparation_iff_add_one_le_encard (by simp)]
  simp [hE.diff_singleton_nonempty e]

@[simp]
lemma loopyOn_tutteConnected_iff (E : Set α) :
    (loopyOn E).TutteConnected (k + 1) ↔ E.Subsingleton ∨ k = 0 := by
  simp [← uniqueBaseOn_empty]

@[simp]
lemma freeOn_tutteConnected_iff (E : Set α) :
    (freeOn E).TutteConnected (k + 1) ↔ E.Subsingleton ∨ k = 0 := by
  rw [← tutteConnected_dual_iff, freeOn_dual_eq, loopyOn_tutteConnected_iff]

lemma tutteConnected_two_iff [M.Nonempty] : M.TutteConnected 2 ↔ M.Connected := by
  rw [← not_iff_not, exists_separation_iff_not_connected, ← one_add_one_eq_two,
    not_tutteConnected_iff_exists]
  simp only [ENat.add_le_right_iff, ENat.one_ne_top, or_false]
  refine ⟨fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP0, IsPredSeparation.nontrivial hP (by simp)⟩,
    fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP0, ?_⟩⟩
  rw [isTutteSeparation_iff_add_one_le_encard (by simp [hP0]), hP0]
  simpa [one_le_encard_iff_nonempty, ← P.nontrivial_def]

lemma TutteConnected.connected [M.Nonempty] (hM : M.TutteConnected k) (hk : 2 ≤ k) :
    M.Connected :=
  tutteConnected_two_iff.1 (hM.mono hk)

lemma TutteConnected.connected' (h : M.TutteConnected (k + 1)) (hne : M.Nonempty)
    (hk : 1 ≤ k) : M.Connected :=
  h.connected (by grw [← hk, one_add_one_eq_two])

lemma TutteConnected.connectedTo (hM : M.TutteConnected k) (hk : 2 ≤ k) {e f}
    (he : e ∈ M.E) (hf : f ∈ M.E) : M.ConnectedTo e f := by
  have : M.Nonempty := ⟨⟨e, he⟩⟩
  exact (hM.connected hk).forall_connectedTo he hf

lemma TutteConnected.loopless (h : M.TutteConnected k) (hk : 2 ≤ k) (hnt : M.E.Nontrivial) :
    M.Loopless := by
  have : M.Nonempty := ⟨hnt.nonempty⟩
  exact (h.connected hk).loopless hnt

lemma TutteConnected.coloopless (h : M.TutteConnected k) (hk : 2 ≤ k) (hnt : M.E.Nontrivial) :
    M.Coloopless := by
  simpa using h.dual.loopless hk (by simpa)

lemma Separation.Nontrivial.one_le_eConn_of_tutteConnected (hP : P.Nontrivial)
    (hM : M.TutteConnected 2) : 1 ≤ P.eConn := by
  have hne : M.Nonempty := ⟨⟨(hP.nonempty true).some, P.subset (hP.nonempty true).some_mem⟩⟩
  rw [tutteConnected_two_iff] at hM
  exact hP.one_le_eConn_of_connected hM

lemma TutteConnected.exists_of_not_tutteConnected_add_one (hM : M.TutteConnected k)
    (hM' : ¬ M.TutteConnected (k + 1)) :
    ∃ (P : M.Separation), P.eConn + 1 = k ∧ P.IsTutteSeparation := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one
  · simp at hM'
  obtain ⟨P, hPconn, hP⟩ := not_tutteConnected_iff_exists.1 hM'
  refine ⟨P, hPconn.antisymm ?_, hP⟩
  by_contra! hcon
  exact (mt <| hM.not_isTutteSeparation (P := P)) (by simpa) <| Order.le_of_lt_add_one hcon

lemma TutteConnected.exists_subsingleton_of_isTutteSeparation (hM : M.TutteConnected (2 + 1))
    (hP : P.eConn ≤ 1) : ∃ i, (P i).Subsingleton := by
  have hP' : ¬ P.IsTutteSeparation := hM.not_isTutteSeparation (P := P) (by basify; lia)
  simp_rw [isTutteSeparation_iff_add_one_le_encard (by basify),
    not_forall, not_le] at hP'
  obtain ⟨i, hlt⟩ := hP'
  refine ⟨i, encard_le_one_iff_subsingleton.1 ?_⟩
  grw [← hP, Order.le_of_lt_add_one hlt]

@[simp]
lemma emptyOn_tutteConnected (α : Type*) (k : ℕ∞) : (emptyOn α).TutteConnected k := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one; simp
  simp [← freeOn_empty, freeOn_tutteConnected_iff]

lemma TutteConnected.of_map {β : Type*} {f : α → β} (hf : InjOn f M.E)
    (hM : (M.map f hf).TutteConnected k) : M.TutteConnected k := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one; simp
  rw [tutteConnected_iff_forall] at hM ⊢
  exact fun P hP hPsep ↦ hM (P.map f hf) (by rwa [Separation.map_eConn]) <| hPsep.map _ hf

lemma TutteConnected.map {β : Type*} (hM : M.TutteConnected k) (f : α → β) (hf : InjOn f M.E) :
    (M.map f hf).TutteConnected k := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one
  · simp
  obtain he | hne := isEmpty_or_nonempty α
  · simp [M.eq_emptyOn]
  obtain ⟨g, hg, hMg⟩ := (M.isoMap f hf).symm.exists_eq_map
  rw [hMg] at hM
  exact hM.of_map

lemma TutteConnected.of_iso {β : Type*} {N : Matroid β} (hM : M.TutteConnected k) (i : M ≂ N) :
    N.TutteConnected k := by
  obtain ⟨rfl, rfl⟩ | ⟨f, hf, rfl⟩ := i.empty_empty_or_exists_eq_map
  · simp
  exact hM.map f hf

lemma Connected.tutteConnected_two (hM : M.Connected) : (M.TutteConnected 2) := by
  obtain rfl | hne := M.eq_emptyOn_or_nonempty; simp
  rwa [tutteConnected_two_iff]

lemma Connected.tutteConnected_one_add_one (hM : M.Connected) : (M.TutteConnected (1 + 1)) :=
  hM.tutteConnected_two

lemma TutteConnected.girth_ge (h : M.TutteConnected (k + 1)) (hlt : 2 * k ≤ M.E.encard) :
    k + 1 ≤ M.girth := by
  simp_rw [le_girth_iff, ← not_lt]
  intro C hC hCcard
  have hle : M.eConn C + 1 ≤ k := by
    grw [hC.eConn_add_one_eq, ← Order.le_of_lt_add_one hCcard, eRk_le_encard]
  have hCfin : C.Finite := by rw [← encard_lt_top_iff]; basify
  have h' := Or.imp Eq.le Eq.le <| h.encard_eq_or_encard_compl_eq (X := C) hle
  nth_grw 1 [M.eConn_le_eRk, ← hC.eRk_add_one_eq, or_iff_right
    ((by simpa using M.isRkFinite_of_finite hCfin))] at h'
  have aux := encard_sdiff_add_encard_of_subset hC.subset_ground
  grw [← encard_sdiff_add_encard_of_subset hC.subset_ground] at hlt
  have := M.eConn_le_encard C
  basify; lia

lemma TutteConnected.simple (h : M.TutteConnected 3) (hM : 4 ≤ M.E.encard) : M.Simple := by
  grw [← three_le_girth_iff, ← (show M.TutteConnected (2 + 1) from h).girth_ge (by simpa),
    show (3 : ℕ∞) = 2 + 1 from rfl]

lemma TutteConnected.girth_ge_of_exists_eConn_ge (h : M.TutteConnected (k + 1))
    (hP : ∃ (P : M.Separation), k ≤ P.eConn) : k + 1 ≤ M.girth := by
  obtain ⟨P, hP⟩ := hP
  refine h.girth_ge ?_
  grw [← encard_sdiff_add_encard_of_subset (P.subset_ground (i := true)), P.compl_true, hP,
    ← M.eConn_le_encard, ← M.eConn_le_encard, P.eConn_eq, P.eConn_eq, two_mul]

/-- Every `(k + 1)`-connected matroid on at most `2k` elements is uniform. -/
lemma TutteConnected.isUniform_of_encard_le (h : M.TutteConnected (k + 1))
    (hle : M.E.encard ≤ 2 * k + 1) : M.IsUniform := by
  intro X hXE
  by_contra! hnot
  rw [not_indep_iff, not_spanning_iff] at hnot
  wlog hXcard : X.encard ≤ k generalizing M X with aux
  · refine aux h.dual (by simpa) (X := M.E \ X) sdiff_subset ?_ ?_
    · rwa [dep_dual_iff, codep_compl_iff, nonspanning_compl_dual_iff, and_comm]
    have := encard_sdiff_add_encard_of_subset hXE
    basify
    omega
  have hXconn : M.eConn X + 1 ≤ k := by grw [eConn_le_eRk, hnot.1.eRk_add_one_le_encard, hXcard]
  refine h.not_isTutteSeparation (P := M.ofSetSep X true) (by simpa) ?_
  simp [isTutteSeparation_iff' true, hnot.1, hnot.2]

/-- Every `(k + 1)`-connected matroid on at most `2k` elements is uniform. -/
lemma TutteConnected.isFiniteUniform_of_encard_le (h : M.TutteConnected (k + 1))
    (hle : M.E.encard ≤ 2 * k + 1) (hk : k ≠ ⊤) :
    ∃ a b n, M.IsFiniteUniform a b n ∧ a ≤ b + 1 ∧ b ≤ a + 1 ∧ n ≤ 2 * k + 1 := by
  wlog hr : M.eRank ≤ M✶.eRank generalizing M with aux
  · have hrr := M.eRank_add_eRank_dual
    obtain ⟨b, a, n, hu, hba, hab, hn⟩ :=
      aux h.dual (by simpa) (by rw [dual_dual]; basify; lia)
    exact ⟨a, b, n, hu.of_dual, hab, hba, hn⟩
  have hfin : M.Finite := by
    grw [finite_iff, ← encard_lt_top_iff, hle]
    enat_to_nat
  obtain ⟨a, b, n, hu, ha, hb, hn⟩ :=
    (h.isUniform_of_encard_le hle).exists_isFiniteUniform_of_finite
  refine ⟨a, b, n, hu, by basify; lia, ?_⟩
  by_contra! hcon
  have hrr := M.eRank_add_eRank_dual
  obtain ⟨X, hXE, hXcard⟩ :=
    exists_subset_encard_eq (k := a + 1) (s := M.E) (by basify; lia)
  have hss := encard_sdiff_add_encard_of_subset hXE
  have hconn : M.eConn X = a := by
    have hc := M.eRk_add_eRk_compl_eq X
    rwa [Spanning.eRk_eq, Spanning.eRk_eq, hu.eRank_eq, ENat.add_eq_add_left_iff,
      or_iff_left (by simp), eq_comm] at hc
    · rw [hu.spanning_iff, and_iff_left sdiff_subset]
      have := encard_sdiff_add_encard_of_subset hXE
      basify <;> lia
    rw [hu.spanning_iff, and_iff_left hXE]
    simp [hXcard]
  have := h.encard_eq_or_encard_compl_eq (X := X) (by basify; lia)
  basify; lia

/-- A `(k + 1)`-connected matroid on at most `2k` elements is a uniform matroid with
`(r, r✶) ∈ {(a, a), (a, a + 1), (a + 1, a)}` for some `a ≤ k`. -/
lemma TutteConnected.isFiniteUniform_of_encard_le' {k : ℕ} (h : M.TutteConnected (k + 1))
    (hle : M.E.encard ≤ 2 * k + 1) : ∃ a ≤ k, M.IsFiniteUniform a a (2 * a) ∨
    M.IsFiniteUniform a (a + 1) (2 * a + 1) ∨
    M.IsFiniteUniform (a + 1) a (2 * a + 1) := by
  obtain ⟨a, b, n, hM, hab, hba, hn⟩ := h.isFiniteUniform_of_encard_le hle (by simp)
  obtain rfl := hM.add_eq
  obtain rfl | hlt := hab.eq_or_lt
  · refine ⟨b, by basify; lia, .inr <| .inr ?_⟩
    convert hM using 1
    lia
  obtain rfl | hlt' := hba.eq_or_lt
  · refine ⟨a,  by basify; lia, .inr <| .inl ?_⟩
    convert hM using 1
    lia
  obtain rfl : a = b := by basify; lia
  refine ⟨a, by basify; lia, .inl ?_⟩
  convert hM using 1
  exact two_mul ..

/-- If a `(k + 1)`-connected matroid `M` has a finite `(k + 1)`-element circuit/cocircuit,
then `M` is a self-dual uniform matroid of rank `k`. -/
lemma IsCircuit.isFiniteUniform_of_isCocircuit_of_tutteConnected {C : Set α} {k : ℕ}
    (hC : M.IsCircuit C) (hC' : M.IsCocircuit C) (hCk : C.encard = k + 1)
    (hM : M.TutteConnected (k + 1)) : M.IsFiniteUniform k k (2 * k) := by
  wlog hr : M.eRank ≤ M✶.eRank generalizing M with aux
  · exact (aux (by simpa) (by simpa) (by simpa) (by simpa using le_of_not_ge hr)).of_dual
  obtain rfl | k := k
  · simpa [← one_le_encard_iff_nonempty, hCk, ← two_le_encard_iff_nontrivial]
      using hC.isCocircuit_inter_nontrivial hC'
  have hConn : M.eConn C = k := by
    simpa [← M.eConn_add_nullity_add_nullity_dual C, hC.nullity_eq, hC'.nullity_eq] using hCk
  have hcard : (M.E \ C).encard = k := by
    simpa [hCk, hConn, add_assoc] using hM.encard_eq_or_encard_compl_eq (X := C) (by simp [hConn])
  have hE : M.E.encard = 2 * (k + 1) := by
    rw [← encard_sdiff_add_encard_of_subset hC.subset_ground, hCk, hcard, mul_add]
    simp [add_assoc, two_mul, one_add_one_eq_two]
  have hr : k + 1 ≤ M.eRank := by
    grw [← M.eRk_le_eRank C, ← ENat.add_one_le_add_one_iff, hC.eRk_add_one_eq, hCk]
    rfl
  have : M.Finite := by grw [finite_iff, ← encard_lt_top_iff, hE, lt_top_iff_ne_top]; simp
  obtain ⟨a, b, n, hM, ha, hb, hn⟩ :=
    (hM.isUniform_of_encard_le (by simp [hE])).exists_isFiniteUniform_of_finite
  have hrr := M.eRank_add_eRank_dual
  convert hM
  all_goals bomega

/-- If a `(k + 1)`-connected matroid `M` has a finite circuit/cocircuit of size `k + 1`,
then `M` is a self-dual uniform matroid of rank `k`. -/
lemma IsCircuit.exists_isFiniteUniform_of_isCocircuit_of_tutteConnected {C : Set α}
    (hC : M.IsCircuit C) (hC' : M.IsCocircuit C) (hCk : C.encard = k + 1) (hk : k ≠ ⊤)
    (hM : M.TutteConnected (k + 1)) : ∃ k₀ : ℕ, k = k₀ ∧ M.IsFiniteUniform k₀ k₀ (2 * k₀) := by
  lift k to ℕ using hk
  exact ⟨k, rfl, hC.isFiniteUniform_of_isCocircuit_of_tutteConnected hC' hCk hM⟩

/-- If `M` is a `3`-connected matroid and `T` is both a triangle and triad, then `M ≃ U₂,₄`. -/
lemma IsTriangle.isFiniteUniform_two_four_of_isTriad {T} (hT : M.IsTriangle T)
    (hT' : M.IsTriad T) (hM : M.TutteConnected 3) : M.IsFiniteUniform 2 2 4 :=
  hT.isCircuit.isFiniteUniform_of_isCocircuit_of_tutteConnected hT'.isCircuit hT.three_elements hM

/-- If `P` is a Tutte separation in a deletion of a `3`-connected matroid, and one side is
small enough, then we can find a triad. -/
lemma TutteConnected.union_isTriad_of_separation_delete {D} (hM : M.TutteConnected 3)
    (hcard : 4 ≤ M.E.encard) {P : (M ＼ D).Separation} (hP : P.IsTutteSeparation)
    (hDE : D ⊆ M.E) (hD : D.Nonempty) (hPD : (P i).encard + D.encard ≤ 3) :
    M.IsTriad (P i ∪ D) := by
  have h1 := hM.simple hcard
  have h2 := hM.dual.simple hcard
  refine isTriangle_of_dep_of_encard_le ?_ <| by grw [encard_union_le, hPD]
  have hd := hP.codep_of_indep (i := i) ?_
  · rw [Coindep.delete_codep_iff] at hd
    · exact hd.1
    refine indep_of_card_lt_girth ?_ hDE
    grw [← three_le_girth]
    have := (hP.nonempty i).encard_pos
    basify <;> lia
  rw [delete_indep_iff, and_iff_left (P.disjoint_delete i)]
  refine indep_of_card_lt_girth ?_
  grw [← three_le_girth]
  have hD' := hD.encard_pos
  basify <;> lia

set_option backward.isDefEq.respectTransparency false in
/-- If `P` is a Tutte separation in a contraction of a `3`-connected matroid, and one side is
small enough, then we can find a triangle. -/
lemma TutteConnected.union_isTriangle_of_separation_contract {C} (hM : M.TutteConnected 3)
    (hcard : 4 ≤ M.E.encard) {P : (M ／ C).Separation} (hP : P.IsTutteSeparation)
    (hCE : C ⊆ M.E) (hC : C.Nonempty) (hPC : (P i).encard + C.encard ≤ 3) :
    M.IsTriangle (P i ∪ C) := by
  simpa using hM.dual.union_isTriad_of_separation_delete (i := i) hcard
    (P := P.induce _) (by simpa) hCE hC (by simpa)

lemma tutteConnected_iff_seqConnected : M.TutteConnected (k + 1) ↔
    M.SeqConnected Matroid.tutteWeight (indicator {i | k < i + 1} ⊤) := by
  simp [seqConnected_indicator_iff_numConnected, TutteConnected]

lemma tutteConnected_iff_seqConnected' : M.TutteConnected k ↔
    M.SeqConnected Matroid.tutteWeight (indicator {i | k < i + 1 + 1} ⊤) := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one <;>
  simp [tutteConnected_iff_seqConnected]

lemma TutteConnected.eConn_cross_le_of_eConn_le_eConn_le_card_ge (hM : M.TutteConnected (k + 1))
    {P Q : M.Separation} (hP : P.eConn ≤ k) (hQ : Q.eConn ≤ k) {b c : Bool}
    (hcard : k ≤ (P b ∩ Q c).encard) (i) : (P.cross Q (!b) (!c) i).eConn ≤ k := by
  rw [tutteConnected_iff_numConnected_tutteWeight_eq_zero] at hM
  refine hM.eConn_union_le_of_eConn_le_eConn_le_ge (fun M X Y hXY hYE ↦ ?_) hP hQ (i := i) ?_
  · grw [eConn_add_tutteWeight_eq _ (hXY.trans hYE), eConn_add_tutteWeight_eq _ hYE, hXY]
  rwa [← eConn_eq _ i, cross_apply_self, eConn_add_tutteWeight_eq _]

lemma TutteConnected.eConn_cross_le_of_eConn_le_eConn_le_card_ge' (hM : M.TutteConnected (k + 1))
    {P Q : M.Separation} (hP : P.eConn ≤ k) (hQ : Q.eConn ≤ k) {b c : Bool}
    (hcard : k ≤ (P (!b) ∩ Q (!c)).encard) : (P.cross Q b c i).eConn ≤ k := by
  simpa using hM.eConn_cross_le_of_eConn_le_eConn_le_card_ge hP hQ hcard i

/-- If `N` is between two `k`-connected matroids in the spanning restriction order,
then `N` is itself `k`-connected. -/
lemma TutteConnected.tutteConnected_of_tutteConnected_isSpanningRestriction
    {M₀ N : Matroid α} (hM₀ : M₀.TutteConnected k) (hM : M.TutteConnected k)
    (hM₀M : M₀ ≤sr M) (hM₀N : M₀ ≤m N) (hNM : N ≤m M) : N.TutteConnected k := by
  obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_exists_eq_add_one; simp
  obtain rfl | hne := eq_or_ne N M
  · assumption
  replace hNM := hM₀M.isSpanningRestriction_right_of_isMinor_isMinor hM₀N hNM
  replace hM₀N := hM₀M.isSpanningRestriction_left_of_isMinor_isMinor hM₀N hNM.isRestriction.isMinor
  rw [tutteConnected_iff_forall] at *
  refine fun P hP hPsep ↦ hM₀ (P.induce M₀) ?_ ?_
  · grw [eConn_induce_le_of_isMinor _ hM₀N.isRestriction.isMinor, hP]
  have hPE {i} : P i ⊆ M.E := P.subset_ground.trans hNM.subset
  simp_rw [isTutteSeparation_iff_forall', ← Separation.nonspanning_not_iff,
    nonspanning_iff, and_iff_left (P.induce M₀).subset_ground, induce_apply_subset _ hM₀N.subset]
    at hPsep ⊢
  intro i hi hs
  specialize hPsep i
  rw [and_iff_left (by grind), imp_not_comm, imp_iff_right
    <| (hM₀N.spanning_of_spanning hs).superset inter_subset_left] at hPsep
  refine hM (P.induce M !i) ?_ ?_
  · grw [Faithful.eConn_eq_of_isMinor hNM.isMinor, hP]
    rw [induce_faithful_iff_of_isSpanningRestriction hNM, Spanning.closure_eq,
      union_eq_self_of_subset_right hNM.subset]
    exact (hM₀M.spanning_of_spanning hs).superset inter_subset_left hPE
  refine isTutteSeparation_iff_forall'.2 fun j hi ↦ ?_
  obtain rfl | rfl := j.eq_or_eq_not i
  · rw [induce_not_apply, inter_eq_self_of_subset_left hPE] at hi
    rw [hNM.isRestriction.indep_iff, and_iff_left P.subset_ground] at hPsep
    contradiction
  rw [induce_apply_self, i.not_not] at ⊢ hi
  have hb := (hM₀M.spanning_of_spanning hs).isBase_of_indep
    (hi.subset (by grind [P.disjoint_bool i]))
  have heq := (hb.eq_of_subset_indep hi (by grind [P.disjoint_bool i])).symm.subset
  grw [sdiff_subset_iff, P.subset_ground, P.subset_ground,
    union_eq_self_of_subset_right inter_subset_left] at heq
  simp [hNM.isMinor.eq_of_ground_subset heq] at hne

lemma TutteConnected.tutteConnected_of_contract_contract {I J : Set α} (hM : M.TutteConnected k)
    (hJ : M.Indep J) (hMJ : (M ／ J).TutteConnected k) (hIJ : I ⊆ J) :
    (M ／ I).TutteConnected k := by
  have hsr := hJ.coindep.delete_isSpanningRestriction
  rw [← tutteConnected_dual_iff] at ⊢ hMJ
  refine hMJ.tutteConnected_of_tutteConnected_isSpanningRestriction hM.dual (by simpa) ?_ ?_
  · exact (contract_isMinor_of_subset _ hIJ).dual
  exact (contract_isMinor ..).dual

lemma TutteConnected.eq_unifOn_of_encard_le_three (hM : M.TutteConnected (2 + 1))
    (hnt : M.E.Nontrivial) (hcard : M.E.encard ≤ 3) :
    ∃ i : ℕ, 0 < i ∧ i < M.E.encard ∧ M = unifOn M.E i := by
  have hl := hM.loopless (by simp) hnt
  have hcl := hM.coloopless (by simp) hnt
  have hne : M.Nonempty := (ground_nonempty_iff _).1 hnt.nonempty
  rw [← two_le_encard_iff_nontrivial] at hnt
  obtain h2 | h3 : M.E.encard = 2 ∨ M.E.encard = 3 := by basify; lia
  · refine ⟨1, by simp, by simp [h2], ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := eq_circuitOn_of_encard_ground_le_two h2.le
    rw [circuitOn_eq_unifOn (n := 1), unifOn_ground_eq]
    simp [encard_pair hab, one_add_one_eq_two]
  obtain ⟨a, b, c, hab, hac, hbc, rfl | rfl⟩ := eq_unifOn_of_encard_ground_eq_three h3
  · exact ⟨1, by simp, by rw [h3]; simp, rfl⟩
  refine ⟨2, by simp, by rw [h3]; simp, ?_⟩
  rw [circuitOn_ground, circuitOn_eq_unifOn]
  exact h3.symm







end Matroid
