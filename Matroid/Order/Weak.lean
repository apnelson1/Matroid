module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Matroid.ForMathlib.Matroid.Closure

import Matroid.Loop

@[expose] public section

open Set
namespace Matroid

variable {α : Type*} {M N M₁ M₂ : Matroid α} {X Y F : Set α}

section Weak

variable {I B D : Set α}

@[mk_iff]
structure WeakLE (N M : Matroid α) : Prop where
  forall_indep_of_indep : ∀ I, N.Indep I → M.Indep I
  ground_eq : N.E = M.E

infixl:50 " ≤w " => Matroid.WeakLE

attribute [grind →] WeakLE.ground_eq

@[grind →]
lemma WeakLE.ground_eq_of_dual (h : N✶ ≤w M✶) : N.E = M.E :=
  h.ground_eq

@[aesop unsafe 10% (rule_sets := [Matroid])]
lemma WeakLE.subset_ground_of_subset_ground_left (h : N ≤w M) (hX : X ⊆ N.E := by grind) :
    X ⊆ M.E :=
  hX.trans h.ground_eq.subset

@[aesop unsafe 10% (rule_sets := [Matroid])]
lemma WeakLE.subset_ground_of_subset_ground_right (h : N ≤w M) (hX : X ⊆ M.E := by grind) :
    X ⊆ N.E :=
  hX.trans h.ground_eq.symm.subset

lemma WeakLE.indep_of_indep (h : N ≤w M) (hI : N.Indep I) : M.Indep I :=
  h.forall_indep_of_indep _ hI

lemma WeakLE.spanning_of_spanning_of_dual {S : Set α} (h : N✶ ≤w M✶) (hS : N.Spanning S) :
    M.Spanning S := by
  rw [spanning_iff_compl_coindep (by grind), ← h.ground_eq_of_dual]
  exact h.forall_indep_of_indep _ <| hS.compl_coindep

lemma WeakLE.nonspanning_of_nonspanning_of_dual {S : Set α} (h : N✶ ≤w M✶) (hS : M.Nonspanning S) :
    N.Nonspanning S := by
  rw [← not_spanning_iff (by grind)] at *
  exact fun hS' ↦ hS <| h.spanning_of_spanning_of_dual hS'

lemma WeakLE.dep_of_dep (h : N ≤w M) (hD : M.Dep D) : N.Dep D := by
  have hIN := h.subset_ground_of_subset_ground_right hD.subset_ground
  contrapose hD
  rw [not_dep_iff] at hD ⊢
  exact h.indep_of_indep hD

lemma weakLE_iff_forall_dep_of_dep : N ≤w M ↔ N.E = M.E ∧ ∀ D, M.Dep D → N.Dep D := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun _ ↦ h.dep_of_dep⟩, fun h ↦ ⟨fun D hD ↦ ?_, h.1⟩⟩
  have hDN : D ⊆ N.E := hD.subset_ground
  have hDM : D ⊆ M.E := hDN.trans_eq h.1
  contrapose hD
  rw [not_indep_iff] at hD ⊢
  exact h.2 _ hD

lemma weakLE_of_forall_not_indep_of_isCircuit (hE : N.E = M.E)
    (hN : ∀ C, M.IsCircuit C → ¬ N.Indep C) : N ≤w M := by
  rw [weakLE_iff_forall_dep_of_dep, and_iff_right hE]
  intro D hD
  obtain ⟨C, hCD, hC⟩ := hD.exists_isCircuit_subset
  exact (not_indep_iff (by grind)).1 fun hi ↦ hN C hC <| hi.subset hCD

lemma WeakLE.refl (M : Matroid α) : M ≤w M where
  forall_indep_of_indep := by simp
  ground_eq := rfl

lemma WeakLE.antisymm (h : N ≤w M) (h' : M ≤w N) : N = M :=
  ext_indep h.ground_eq fun _ _ ↦ ⟨h.indep_of_indep, h'.indep_of_indep⟩

lemma WeakLE.trans {M₁ M₂ M₃ : Matroid α} (h : M₁ ≤w M₂) (h' : M₂ ≤w M₃) : M₁ ≤w M₃ where
  forall_indep_of_indep _ := h'.indep_of_indep ∘ h.indep_of_indep
  ground_eq := h.ground_eq.trans h'.ground_eq

lemma WeakLE.delete (h : N ≤w M) (D : Set α) : N ＼ D ≤w M ＼ D := by
  suffices ∀ (I : Set α), N.Indep I → Disjoint I D → M.Indep I by
    simpa +contextual [weakLE_iff, h.ground_eq]
  exact fun I hI _ ↦ h.indep_of_indep hI

lemma WeakLE.loops_subset_loops (h : N ≤w M) : M.loops ⊆ N.loops := by
  intro e he
  by_contra hcon
  rw [mem_loops_iff, not_isLoop_iff _] at hcon
  · rw [mem_loops_iff] at he
    exact he.dep.not_indep <| h.indep_of_indep (show N.Indep {e} by simpa)
  grw [h.ground_eq]
  exact mem_of_mem_of_subset he <| loops_subset_ground ..

lemma contract_weakLE_delete (M : Matroid α) (X : Set α) : M ／ X ≤w M ＼ X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  rw [hI.contract_eq_contract_delete]
  simp only [weakLE_iff, delete_indep_iff, hI.indep.contract_indep_iff, and_imp, delete_ground,
    contract_ground, sdiff_sdiff, union_sdiff_self, union_eq_self_of_subset_left hI.subset,
    and_true]
  refine fun J hJI hi hJ'  ↦ ⟨hi.subset subset_union_left, ?_⟩
  simpa only [sdiff_union_self, disjoint_union_right, and_iff_left hJI] using hJ'.union_right hJI

lemma WeakLE.exists_isBasis'_subset_isBasis' (h : N ≤w M) (X : Set α) :
    ∃ I J, N.IsBasis' I X ∧ M.IsBasis' J X ∧ I ⊆ J := by
  obtain ⟨I, hI⟩ := N.exists_isBasis' X
  obtain ⟨J, hJ⟩ := (h.indep_of_indep hI.indep).subset_isBasis'_of_subset hI.subset
  exact ⟨I, J, hI, hJ⟩

lemma WeakLE.exists_isBasis_subset_isBasis (h : N ≤w M) (X : Set α) (hX : X ⊆ M.E) :
    ∃ I J, N.IsBasis I X ∧ M.IsBasis J X ∧ I ⊆ J := by
  obtain ⟨I, hI⟩ := N.exists_isBasis X
  obtain ⟨J, hJ⟩ := (h.indep_of_indep hI.indep).subset_isBasis_of_subset hI.subset
  exact ⟨I, J, hI, hJ⟩

lemma WeakLE.exists_isBase_subset_isBase (h : N ≤w M) :
    ∃ I J, N.IsBase I ∧ M.IsBase J ∧ I ⊆ J := by
  obtain ⟨I, J, hI, hJ, hIJ⟩ := h.exists_isBasis_subset_isBasis M.E rfl.subset
  rw [isBasis_ground_iff] at hJ
  rw [← h.ground_eq, isBasis_ground_iff] at hI
  exact ⟨I, J, hI, hJ, hIJ⟩

lemma WeakLE.eRk_le (h : N ≤w M) (X : Set α) : N.eRk X ≤ M.eRk X := by
  obtain ⟨I, hI⟩ := N.exists_isBasis' X
  grw [← hI.encard_eq_eRk, ← M.eRk_mono hI.subset, (h.indep_of_indep hI.indep).eRk_eq_encard]

lemma WeakLE.eRank_le (h : N ≤w M) : N.eRank ≤ M.eRank := by
  grw [← eRk_ground, ← eRk_ground, h.ground_eq, h.eRk_le]

end Weak
