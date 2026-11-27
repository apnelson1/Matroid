module

public import Matroid.Connectivity.ConnSystem.Matroid

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Matroid.Connectivity.Nat
import Matroid.ForMathlib.Card
import Matroid.ForMathlib.Function
import Matroid.ForMathlib.Topology.ENat

@[expose] public section

open Set Function

namespace Matroid

variable {α ι : Type*} {M : Matroid α} {e f x y : α} {C D : Set α}

section Multi

variable {I X : ι → Set α}

lemma multiConn_le_multiConn_delete_add_encard (M : Matroid α)
    (hdj : Pairwise (Disjoint on X)) (D : Set α) :
    M.multiConn X ≤ (M ＼ D).multiConn X + D.encard := by
  choose I hI using fun i ↦ (M ＼ D).exists_isBasis' (X i)
  choose J hJ using fun i ↦ (hI i).indep.of_delete.subset_isBasis'_of_subset (hI i).subset
  have hID (i) : Disjoint (I i) D := (subset_sdiff.1 (hI i).indep.subset_ground).2
  obtain rfl : I = fun i ↦ J i \ D := by
    refine funext fun i ↦ (hI i).eq_of_subset_indep ?_ (subset_sdiff.2 ⟨(hJ i).2, hID i⟩)
      (sdiff_subset.trans (hJ i).1.subset)
    rw [delete_indep_iff, and_iff_left disjoint_sdiff_left]
    exact (hJ i).1.indep.sdiff D
  grw [multiConn_eq_nullity_iUnion'' hdj hI, multiConn_eq_nullity_iUnion'' hdj (fun i ↦ (hJ i).1),
    nullity_delete_of_disjoint _ (by simp [disjoint_sdiff_left]),
    ← iUnion_sdiff, ← nullity_union_le_nullity_add_encard, sdiff_union_self]
  exact M.nullity_le_of_subset subset_union_left

lemma multiConn_project_eq_multiConn_contract (M : Matroid α) (C : Set α) :
    (M.project C).multiConn (ι := ι) = (M ／ C).multiConn := by
  ext X
  wlog hXE : ∀ i, X i ⊆ M.E generalizing X with aux
  · rw [← multiConn_inter_ground, aux _ (by simp), ← multiConn_inter_ground, eq_comm,
      ← multiConn_inter_ground]
    simp [inter_assoc]
  rwa [eq_comm, ← (M ／ C).multiConn_restrict_of_subset (R := M.E), project]

end Multi

section Dual

variable {ι : Type*} {I X : ι → Set α}

lemma multiConn_dual_eq_eRank_project (hdj : Pairwise (Disjoint on X)) (hu : ⋃ i, X i = M.E)
    (hI : ∀ i, (M.project (M.E \ X i)).IsBasis (I i) (X i)) :
    M✶.multiConn X = (M.project (⋃ i, I i)).eRank := by
  have hXE (i) : X i ⊆ M.E := by grw [← hu, ← subset_iUnion]
  have hI' (i) : M✶.IsBasis (X i \ I i) (X i) := by
    rw [← isBase_restrict_iff, ← delete_compl, ← dual_contract, dual_ground,
      dual_isBase_iff _, ← isBasis_ground_iff, contract_ground, sdiff_sdiff_cancel_left (hXE i),
      sdiff_sdiff_cancel_left (hI i).subset, ← project_isBasis_iff disjoint_sdiff_right]
    · exact hI i
    grw [contract_ground, sdiff_sdiff_cancel_left (hXE i), sdiff_subset]
  rw [multiConn_eq_nullity_iUnion'' hdj (fun i ↦ (hI' i).isBasis'), nullity_eq_eRank_restrict_dual,
    ← delete_compl (by grw [iUnion_mono (fun _ ↦ sdiff_subset), hu, dual_ground]),
    dual_delete_dual, dual_ground, eRank_project]
  congr
  grw [subset_antisymm_iff, sdiff_subset_iff, ← iUnion_union_distrib, subset_sdiff,
    iUnion_congr (fun i ↦ sdiff_union_of_subset (hI i).subset), hu, and_iff_right rfl.subset,
    ← hu, and_iff_right (iUnion_mono (fun i ↦ (hI i).subset)), disjoint_iUnion_right]
  simp_rw [disjoint_iUnion_left]
  intro i j
  obtain rfl | hne := eq_or_ne i j
  · exact disjoint_sdiff_right
  exact (hdj hne).symm.mono (hI j).subset sdiff_subset

lemma multiConn_dual_eq_eRank_contract (hdj : Pairwise (Disjoint on X)) (hu : ⋃ i, X i = M.E)
    (hI : ∀ i, (M ／ (M.E \ X i)).IsBasis (I i) (X i)) :
    M✶.multiConn X = (M ／ (⋃ i, I i)).eRank := by
  rw [multiConn_dual_eq_eRank_project hdj hu, eRank_project]
  intro i
  rw [project_isBasis_iff disjoint_sdiff_right]
  exact hI i

end Dual

section Local

variable {I X C : Set α}

lemma project_nullity_eq_nullity_add_eLocalConn (M : Matroid α) (X C : Set α) :
    (M.project C).nullity X = M.nullity X + M.eLocalConn X C := by
  wlog hX : X ⊆ M.E generalizing X with aux
  · rw [nullity_eq_nullity_inter_ground_add_encard_diff, project_ground,
      M.nullity_eq_nullity_inter_ground_add_encard_diff, ← eLocalConn_inter_ground_left,
      aux _ inter_subset_right, add_right_comm]
  wlog hC : M.Indep C generalizing C with aux
  · obtain ⟨I, hI⟩ := M.exists_isBasis' C
    rw [hI.project_eq_project, aux _ hI.indep, ← eLocalConn_closure_right, hI.closure_eq_closure,
      eLocalConn_closure_right]
  obtain ⟨J, hJ⟩ := (M.project C).exists_isBasis X
  obtain ⟨K, hK, hJK⟩ := hJ.indep.of_project.subset_isBasis_of_subset hJ.subset
  have hKX := hK.subset
  obtain ⟨hJ'b, hCJ⟩ := hC.project_isBasis_iff.1 hJ
  have hb : M.IsBasis (C ∪ J) (C ∪ K) := by
    exact hJ'b.isBasis_subset (by grind) (union_subset_union_right _ hK.subset)
  rw [hK.eLocalConn_eq hC.isBasis_self, union_comm, hb.nullity_eq, hK.nullity_eq, hJ.nullity_eq,
    ← encard_union_eq (by grind), ← encard_union_eq (by grind)]
  congr
  grind

/-- An explicit description of the slack term in the monotonicity of local connectivity -/
lemma eLocalConn_add_project_eLocalConn_of_subset (M : Matroid α) {X Y : Set α} (hXY : X ⊆ Y)
    (Z : Set α) :
    M.eLocalConn X Z + (M.project X).eLocalConn Y Z = M.eLocalConn Y Z := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  obtain ⟨J, hJ⟩ := (M.project I).exists_isBasis' Y
  obtain ⟨hIJ, hdj⟩ := hI.indep.project_isBasis'_iff.1 hJ
  rw [union_eq_self_of_subset_left (hI.subset.trans hXY)] at hIJ
  rw [hI.project_eq_project, hJ.eLocalConn_eq_nullity_project_right, project_project, union_comm,
    ← project_project, hI.eLocalConn_eq_nullity_project_right,
    hIJ.eLocalConn_eq_nullity_project_right, add_comm, nullity_project_add_nullity_eq,
    union_comm, hdj.symm.inter_eq]
  simp

lemma eLocalConn_union_eq_eLocalConn_project_add_eLocalConn (M : Matroid α) (X Y C : Set α) :
    M.eLocalConn (X ∪ C) Y = (M.project C).eLocalConn X Y + M.eLocalConn Y C := by
  rw [eq_comm, ← M.eLocalConn_add_project_eLocalConn_of_subset (Y := X ∪ C) subset_union_right,
    add_comm, eLocalConn_comm, ← (M.project C).eLocalConn_closure_left, project_closure,
    ← (M.project C).eLocalConn_closure_left (X := X ∪ C), project_closure, union_assoc, union_self]

lemma eLocalConn_eq_eLocalConn_project_add_eLocalConn_of_subset_left (M : Matroid α) (hCX : C ⊆ X)
    (Y : Set α) : M.eLocalConn X Y = (M.project C).eLocalConn X Y + M.eLocalConn Y C := by
  rw [← union_eq_self_of_subset_right hCX, eLocalConn_union_eq_eLocalConn_project_add_eLocalConn,
    union_eq_self_of_subset_right hCX]

lemma eLocalConn_eq_eLocalConn_project_add_eLocalConn_of_subset_right {Y : Set α} (M : Matroid α)
    (X : Set α) (hY : C ⊆ Y) :
      M.eLocalConn X Y = (M.project C).eLocalConn X Y + M.eLocalConn X C := by
    rw [eLocalConn_comm, eLocalConn_eq_eLocalConn_project_add_eLocalConn_of_subset_left _ hY,
      eLocalConn_comm]

lemma eLocalConn_project_le_of_subset_left (M : Matroid α) (hCX : C ⊆ X) (Y : Set α) :
    (M.project C).eLocalConn X Y ≤ M.eLocalConn X Y := by
  grw [← M.eLocalConn_add_project_eLocalConn_of_subset hCX Y, ← le_add_self]

lemma eLocalConn_project_le_of_subset_right {Y : Set α} (M : Matroid α) (X : Set α) (hCY : C ⊆ Y) :
    (M.project C).eLocalConn X Y ≤ M.eLocalConn X Y := by
  grw [eLocalConn_comm, eLocalConn_project_le_of_subset_left M hCY, eLocalConn_comm]

lemma eLocalConn_project_le_of_subset {Y : Set α} (M : Matroid α) (hCXY : C ⊆ X ∪ Y) :
    (M.project C).eLocalConn X Y ≤ M.eLocalConn X Y := by
  grw [← inter_eq_self_of_subset_left hCXY, inter_union_distrib_left, ← project_project,
    eLocalConn_project_le_of_subset_right _ _ inter_subset_right,
    eLocalConn_project_le_of_subset_left _ inter_subset_right]

end Local

section Multi

variable {I X : ι → Set α}

private lemma multiConn_add_tsum_eLocalConn_eq_aux {ι : Type*} {I : ι → Set α}
    (hI : ∀ i, M.Indep (I i)) (hC : M.Indep C) (hdj : Pairwise (Disjoint on I))
    (hIC : ∀ i, Disjoint (I i) C) (a : ι) :
    (M.project C).multiConn I + ∑' i : {i // i ≠ a}, M.eLocalConn (I i) C =
    M.multiConn I + (M.project (I a)).eLocalConn (⋃ i : {i // i ≠ a}, I i) C := by
  choose J hJ using fun i ↦ (M.project C).exists_isBasis (I i)
  rw [multiConn_eq_nullity_iUnion hdj (fun i ↦ (hI i).isBasis_self),
    multiConn_eq_nullity_iUnion'' hdj (fun i ↦ (hJ i).isBasis')]
  have hJ' := hJ
  simp_rw [hC.project_isBasis_iff, forall_and, union_comm C] at hJ'
  have hrw (i : {i // i ≠ a}) : M.eLocalConn (I i) C = (I i \ J i).encard := by
    rw [(hI i).isBasis_self.eLocalConn_eq_of_disjoint hC.isBasis_self (hIC _),
    (hJ'.1 _).nullity_eq, ← sdiff_sdiff, sdiff_sdiff_comm,
    union_sdiff_cancel_right (by simp [(hIC _).inter_eq])]
  have hrwu (X : ι → Set α) : (⋃ i, X i) = X a ∪ ⋃ i : {i // i ≠ a}, X i := by
    convert biUnion_insert a {a}ᶜ X with i
    · simp [em]
    apply iUnion_subtype
  rw [tsum_congr hrw, ENat.tsum_encard_eq_encard_iUnion,
    ← Disjoint.nullity_union_eq_of_subset_closure, hrwu J, union_assoc,
    ← iUnion_union_distrib, iUnion_congr (fun i : {i // i ≠ a} ↦ union_sdiff_cancel (hJ i).subset),
    ← (hJ a).indep.nullity_project_of_disjoint, ← (hJ a).project_eq_project, project_project,
    union_comm, ← project_project, hrwu I, ← Indep.nullity_project_of_disjoint (hI a),
    project_nullity_eq_nullity_add_eLocalConn]
  · simp only [ne_eq, disjoint_iUnion_right, Subtype.forall]
    exact fun i hia ↦ (hdj hia).symm
  · simp only [ne_eq, disjoint_iUnion_right, Subtype.forall]
    exact fun i hia ↦ (hdj hia).symm.mono_left (hJ a).subset
  · simp only [ne_eq, disjoint_iUnion_right, disjoint_iUnion_left, Subtype.forall]
    refine fun i hi j ↦ ?_
    obtain rfl | hne := eq_or_ne i j
    · exact disjoint_sdiff_right
    exact (hdj hne.symm).mono (hJ j).subset sdiff_subset
  · simp only [ne_eq, project_closure, iUnion_subset_iff, Subtype.forall]
    intro i hia
    grw [sdiff_subset, (hJ i).subset_closure, project_closure, closure_subset_closure,
      ← subset_iUnion J i]
    rfl
  · exact fun ⟨i,hi⟩ ⟨j,hj⟩ hne ↦ (hdj (show i ≠ j by simpa using hne)).mono (by simp) (by simp)

private lemma multiConn_add_tsum_eLocalConn_eq_aux' {ι : Type*} {I : ι → Set α}
    (hI : ∀ i, M.Indep (I i)) (hC : M.Indep C) (a : ι) :
    (M.project C).multiConn I + ∑' i : {i // i ≠ a}, M.eLocalConn (I i) C =
    M.multiConn I + (M.project (I a)).eLocalConn (⋃ i : {i // i ≠ a}, I i) C := by
  set M' : Matroid (α × Option ι) := M.comap Prod.fst with hM'_def
  set I' : ι → Set (α × Option ι) := fun i ↦ (·, some i) '' (I i) with hI'_def
  set C' : Set (α × Option ι) := (·, none) '' C with hC'_def
  have hrw1 : M.multiConn I = M'.multiConn I' := by
    simp [I', M', image_image]
  have hrw2 (i : {i // i ≠ a}) : M.eLocalConn (I i) C = M'.eLocalConn (I' i.1) C' := by
    simp [hM'_def, I', C', image_image]
  have hrw3 : (M.project C).multiConn I = (M'.project C').multiConn I' := by
    simp [C', M', I', ← project_comap_image, image_image]
  have hrw4 : (M.project (I a)).eLocalConn (⋃ i : {i // i ≠ a}, I i) C =
      (M'.project (I' a)).eLocalConn (⋃ i : {i // i ≠ a}, I' i) C' := by
    simp [M', I', C', ← project_comap_image, image_image, image_iUnion]
  rw [hrw1, tsum_congr hrw2, hrw3, hrw4, multiConn_add_tsum_eLocalConn_eq_aux]
  · simp only [comap_indep_iff, image_image, image_id', hI, true_and, M', I']
    exact fun i ↦ LeftInvOn.injOn_image fun ⦃x⦄ ↦ congrFun rfl
  · simp only [comap_indep_iff, image_image, image_id', hC, true_and, M', C']
    exact LeftInvOn.injOn_image fun ⦃x⦄ ↦ congrFun rfl
  · simp +contextual [Pairwise, disjoint_iff_forall_ne, I']
  simp [I', C', disjoint_iff_forall_ne]

lemma multiConn_project_add_tsum_eLocalConn_ne_eq (M : Matroid α) (X : ι → Set α) (C : Set α)
    (a : ι) : (M.project C).multiConn X + ∑' i : {i | i ≠ a}, M.eLocalConn (X i) C =
    M.multiConn X + (M.project (X a)).eLocalConn (⋃ i ≠ a, X i) C := by
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  have hrwC : (M.project (X a)).closure C = (M.project (X a)).closure J := by
    simp only [project_closure, closure_union_congr_left hJ.closure_eq_closure]
  choose I hI using fun i ↦ M.exists_isBasis' (X i)
  rw [← multiConn_closure_congr (fun i ↦ (hI i).closure_eq_closure), hJ.project_eq_project,
    ← eLocalConn_closure_closure, hrwC, (hI a).project_eq_project]
  convert multiConn_add_tsum_eLocalConn_eq_aux' (fun i ↦ (hI i).indep) hJ.indep a using 2
  · apply multiConn_closure_congr fun i ↦ ?_
    rw [project_closure, ← closure_union_congr_left (hI i).closure_eq_closure, ← project_closure]
  · apply tsum_congr
    simp only [ne_eq, Subtype.forall]
    rintro i -
    rw [← eLocalConn_closure_closure, ← (hI i).closure_eq_closure, ← hJ.closure_eq_closure,
      eLocalConn_closure_closure]
  rw [← eLocalConn_closure_closure, eq_comm, ← eLocalConn_closure_closure]
  simp only [project_closure, closure_union_closure_left_eq, union_assoc, union_self]
  rw [closure_union_congr_left
    (closure_iUnion_congr _ _ (fun i : {i // i ≠ a} ↦ (hI i).closure_eq_closure)), iUnion_subtype]





  -- obtain hι | hι := subsingleton_or_nontrivial ι
  -- · simp [tsub_eq_zero_iff_le]
  -- obtain ⟨I, hI⟩ := M.exists_isBasis' X
  -- have hI' (i : ι) : M.IsBasis' I ((fun (i : ι) ↦ X) i) := hI
  -- rw [multiConn_eq_comap_nullity hI']

lemma multiConn_project_add_tsum_eLocalConn_eq (M : Matroid α) (X : ι → Set α) (C : Set α) :
    (M.project C).multiConn X + ∑' i, M.eLocalConn (X i) C
      = M.multiConn X + M.eLocalConn (⋃ i, X i) C := by
  obtain hι | ⟨⟨a⟩⟩ := isEmpty_or_nonempty ι; simp
  rw [← M.eLocalConn_add_project_eLocalConn_of_subset (X := X a) (subset_iUnion ..) (Z := C),
    ← tsum_univ, show univ = insert a {i | i ≠ a} by ext; simp [em],
    tsum_insert (f := fun i ↦ M.eLocalConn (X i) C) (by simp),
    add_comm (M.eLocalConn ..), add_comm (M.eLocalConn ..), ← add_assoc, ← add_assoc,
    multiConn_project_add_tsum_eLocalConn_ne_eq, ← eLocalConn_closure_left,
    project_closure_eq_project_closure_union, eLocalConn_closure_left]
  convert rfl
  rw [union_comm, ← biUnion_univ, show univ = insert a {a}ᶜ by ext; simp [em]]
  simp

lemma multiConn_union_eq_multiConn_project_add (M : Matroid α) (X : ι → Set α) (A : Set α) :
    M.multiConn (fun i ↦ X i ∪ A) = (M.project A).multiConn X + (ENat.card ι - 1) * M.eRk A := by
  obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp [tsub_eq_zero_iff_le]
  convert Eq.symm <| M.multiConn_project_add_tsum_eLocalConn_ne_eq (fun i ↦ (X i ∪ A)) A i using 1
  · rw [← eLocalConn_closure_right, union_comm, ← project_project,
      project_closure_congr (Y := ∅) (by simp), eLocalConn_closure_right, eLocalConn_empty,
      add_zero]
  rw [tsum_congr (fun _ ↦ M.eLocalConn_comm ..), tsum_congr (fun _ ↦ M.eLocalConn_subset (by simp)),
    ENat.tsum_const, ENat.card_coe_setOf_ne, mul_comm]
  convert rfl using 2
  apply multiConn_closure_congr
  simp

lemma multiConn_project_add_disjoint (M : Matroid α) {C : Set α} (hCX : C ⊆ ⋃ i, X i)
    (hdj : Pairwise (Disjoint on X)) (hC : M.Indep C) :
    (M.project C).multiConn X + ∑' i, (M.project (X i ∩ C)).eLocalConn (X i) C = M.multiConn X := by
  choose I hI using fun i ↦ (M.project (X i ∩ C)).exists_isBasis' (X i)
  have h' (i) : (M.project (X i ∩ C)).IsBasis' (C \ X i) C := by
    rw [(hC.inter_left _).project_isBasis'_iff, inter_comm, and_iff_left disjoint_sdiff_inter.symm,
      inter_union_sdiff, union_eq_self_of_subset_left inter_subset_left]
    exact hC.isBasis_self.isBasis'
  choose J hJ using fun i ↦ (M.project C).exists_isBasis' (I i)
  have hJX (i : ι) : (M.project C).closure (I i) = (M.project C).closure (X i) := by
    rw [← inter_union_sdiff C (X i), ← project_project, inter_comm, project_closure,
      closure_union_congr_left (hI i).closure_eq_closure, project_closure]
    simp only [union_sdiff_self, project_project, project_closure]
    convert rfl using 2
    grind
  have hdjC (i) : Disjoint (I i) C := by
    rw [← inter_eq_self_of_subset_left (hI i).subset, disjoint_iff_inter_eq_empty, inter_assoc,
      ((hC.inter_left _).project_isBasis'_iff.1 (hI i)).2.symm.inter_eq]
  have hI' (i) := (hC.inter_left _).project_isBasis'_iff.1 (hI i)
  have hb (i) : M.IsBasis' ((C ∩ X i) ∪ I i) (X i) := by
    convert ((hC.inter_left _).project_isBasis'_iff.1 (hI i)).1 using 2 <;> grind
  have hsumrw (i) : (M.project (X i ∩ C)).eLocalConn (X i) C = (I i \ J i).encard := by
    rw [(hI i).eLocalConn_eq_of_disjoint' (h' i) (disjoint_sdiff_right.mono_left (hI i).subset),
      inter_comm, (hC.inter_right _).nullity_project_of_disjoint, union_comm (I i), ← union_assoc,
      inter_union_sdiff]
    · rw [(hC.project_isBasis'_iff.1 (hJ i)).1.nullity_eq, ← sdiff_sdiff, union_sdiff_left,
      (hdjC i).sdiff_eq_left]
    simp only [disjoint_union_right]
    exact ⟨(hdjC i).symm.mono_left inter_subset_left, disjoint_sdiff_inter.symm⟩
  rw [← multiConn_closure_congr hJX, multiConn_eq_nullity_iUnion' _ hJ,
    hC.nullity_project_of_disjoint _, tsum_congr hsumrw, multiConn_eq_nullity_iUnion' _ hb,
    ENat.tsum_encard_eq_encard_iUnion, ← Disjoint.nullity_union_eq_of_subset_closure,
    union_assoc, ← iUnion_union_distrib, iUnion_congr (fun i ↦ union_sdiff_cancel (hJ i).subset),
    iUnion_union_distrib, ← inter_iUnion, inter_eq_self_of_subset_left hCX]
  · simp only [disjoint_iUnion_right, disjoint_union_left, disjoint_iUnion_left]
    refine fun i ↦ ⟨(hdjC i).symm.mono_right sdiff_subset, fun j ↦ ?_⟩
    obtain rfl | hne := eq_or_ne i j
    · exact disjoint_sdiff_right
    grw [(hJ j).subset, sdiff_subset, (hI _).subset, (hI _).subset]
    exact hdj hne.symm
  · refine iUnion_subset fun i ↦ ?_
    grw [sdiff_subset, union_comm, ← project_closure, ← subset_iUnion (s := J) (i := i),
      (hJ i).closure_eq_closure, ← (M.project C).subset_closure _ (hI i).indep.subset_ground]
  · exact hdj.mono fun i j hdj' ↦ hdj'.mono (sdiff_subset.trans (hI i).subset)
      (sdiff_subset.trans (hI j).subset)
  · exact hdj.mono fun i j ↦ Disjoint.mono (by simp [(hI i).subset]) (by simp [(hI j).subset])
  · simp only [disjoint_iUnion_right]
    exact fun i ↦ (hdjC i).symm.mono_right (hJ i).subset
  exact hdj.mono fun i j ↦ Disjoint.mono ((hJ i).subset.trans (hI i).subset)
    ((hJ j).subset.trans (hI j).subset)

lemma multiConn_project_add_of_subset (M : Matroid α) {C : ι → Set α} (hCX : ∀ i, C i ⊆ X i)
    (hdj : Pairwise (Disjoint on C)) (hi : M.Indep (⋃ i, C i)) : (M.project (⋃ i, C i)).multiConn X
    + ∑' i, (M.project (C i)).eLocalConn (X i) (⋃ i, C i) = M.multiConn X := by
  have hrw (j) : (·, j) '' X j ∩ ⋃ i, (·, i) '' (C i) = (·, j) '' C j := by aesop
  convert (M.comap Prod.fst).multiConn_project_add_disjoint (C := ⋃ i, (·, i) '' (C i))
    (X := fun i ↦ (·, i) '' (X i)) (iUnion_mono fun i ↦ image_mono (hCX i)) _ _ with i
  · simp_rw [← project_comap_image, image_iUnion, image_image, image_id', multiConn_comap,
      image_image, image_id']
  · simp [← project_comap_image, image_image, image_iUnion, hrw]
  · simp [image_image]
  · simp +contextual [Pairwise, disjoint_iff_forall_ne]
  simp only [comap_indep_iff, image_iUnion, image_image, image_id', hi, true_and]
  rwa [injOn_prod_fst_mk_left_iff_pairwise_disjoint]

lemma multiConn_project_le (M : Matroid α) {C : Set α} (hC : C ⊆ ⋃ i, X i) :
    (M.project C).multiConn X ≤ M.multiConn X := by
  obtain hι | hι := isEmpty_or_nonempty ι; simp
  obtain ⟨I, hI⟩ := M.exists_isBasis' C
  have chooser (e) : e ∈ I →  ∃ i, e ∈ X i := fun h ↦ by simpa using (hI.subset.trans hC) h
  choose! inds hinds using chooser
  have h_eq : ⋃ i, I ∩ inds ⁻¹' {i} = I := by
    rw [← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, inter_univ]
  rw [← M.multiConn_project_add_of_subset (C := fun i ↦ I ∩ inds ⁻¹' {i}) (X := X) ?_]
  · grw [h_eq, hI.project_eq_project, ← le_self_add]
  · simp +contextual [Pairwise, disjoint_left]
  · rw [h_eq]
    exact hI.indep
  simp only [subset_def, mem_inter_iff, mem_preimage, mem_singleton_iff, and_imp]
  rintro i e hei rfl
  exact hinds e hei

lemma multiConn_contract_le (M : Matroid α) {C : Set α} (hC : C ⊆ ⋃ i, X i) :
    (M ／ C).multiConn X ≤ M.multiConn X := by
  grw [← multiConn_project_eq_multiConn_contract, multiConn_project_le _ hC]

lemma multiConn_le_multiConn_project_add_mul_eLocalConn
    (M : Matroid α) (X : ι → Set α) (C : Set α) :
    M.multiConn X ≤ (M.project C).multiConn X + (ENat.card ι - 1) * M.eLocalConn (⋃ i, X i) C := by
  obtain hι | ⟨⟨a⟩⟩ := isEmpty_or_nonempty ι; simp
  have hle := (M.multiConn_project_add_tsum_eLocalConn_ne_eq X C a).symm.le
  grw [← le_self_add] at hle
  grw [hle, add_le_add_right]
  grw [tsum_le_tsum (g := fun i ↦ M.eLocalConn (⋃ j, X j) C)
    fun i ↦ eLocalConn_mono_left _ (by simp [subset_iUnion]) _, ENat.tsum_const,
    ENat.card_coe_setOf_ne, mul_comm]

lemma multiConn_project_le_multiConn_add (M : Matroid α) (X : ι → Set α) (C : Set α) :
    (M.project C).multiConn X ≤ M.multiConn X + M.eRk C := by
  grw [← M.eLocalConn_le_eRk_right (⋃ i, X i) C, ← M.multiConn_project_add_tsum_eLocalConn_eq,
    ← le_self_add]

lemma multiConn_project_eq_multiConn_add_iff (M : Matroid α) {X : ι → Set α} {C : Set α}
    (hXfin : M.multiConn X ≠ ⊤) (hXE : ∀ i, X i ⊆ M.E) (hCfin : M.IsRkFinite C) (hCE : C ⊆ M.E):
    (M.project C).multiConn X = M.multiConn X + M.eRk C ↔
      C ⊆ M.closure (⋃ i, X i) ∧ ∀ i, M.Skew (X i) C := by
  have hlt : (M.project C).multiConn X < ⊤ := by
    grw [M.multiConn_project_le_multiConn_add]
    simpa [hCfin, lt_top_iff_ne_top]
  rw [← M.eLocalConn_add_eRelRk_union_eq_eRk C (⋃ i, X i), ← add_assoc, eLocalConn_comm,
    ← multiConn_project_add_tsum_eLocalConn_eq, add_assoc, ENat.eq_add_left_iff, add_eq_zero,
      tsum_eq_zero_iff, eRelRk_eq_zero_iff, union_subset_iff,
      and_iff_left (M.subset_closure _), and_comm, or_iff_left hlt.ne]
  convert Iff.rfl with i
  rw [eLocalConn_eq_zero]

lemma multiConn_projectElem_eq_multiConn_add_iff (M : Matroid α) {X : ι → Set α} {e : α}
    (hXfin : M.multiConn X ≠ ⊤) (he : M.IsNonloop e) :
    (M.project {e}).multiConn X = M.multiConn X + 1 ↔
      e ∈ M.closure (⋃ i, X i) ∧ ∀ i, e ∉ M.closure (X i) := by
  wlog hXE : ∀ i, X i ⊆ M.E generalizing X with aux
  · rw [← multiConn_inter_ground, ← M.multiConn_inter_ground, project_ground, aux
      (by rwa [multiConn_inter_ground]) (fun i ↦ inter_subset_right), ← iUnion_inter]
    simp
  rw [← he.eRk_eq, multiConn_project_eq_multiConn_add_iff _ hXfin hXE (by simp)
    (by simpa using he.mem_ground), singleton_subset_iff]
  simp_rw [he.skew_right_iff (hXE _)]

end Multi

section Pair

variable {X Y I J}

@[simp]
lemma eConn_dual_contract (M : Matroid α) (X Y) : (M✶ ／ X).eConn Y = (M ＼ X).eConn Y := by
  rw [← eConn_dual, dual_contract_dual]

@[simp]
lemma eConn_dual_delete (M : Matroid α) (X Y) : (M✶ ＼ X).eConn Y = (M ／ X).eConn Y := by
  rw [← eConn_dual, dual_delete_dual]

lemma eLocalConn_delete_le (M : Matroid α) : (M ＼ D).eLocalConn X Y ≤ M.eLocalConn X Y := by
  rw [eLocalConn_delete_eq]
  exact M.eLocalConn_mono sdiff_subset sdiff_subset

lemma eLocalConn_eq_eConn_restrict (M : Matroid α) (hXY : Disjoint X Y) :
    M.eLocalConn X Y = (M ↾ (X ∪ Y)).eConn X := by
  rw [eConn_eq_eLocalConn, eLocalConn_restrict_of_subset _ subset_union_left (by grind)]
  simp [hXY.sdiff_eq_right]

lemma eLocalConn_project_eq_eLocalConn_contract_diff (M : Matroid α) (X Y C : Set α) :
    (M.project C).eLocalConn X Y = (M ／ C).eLocalConn (X \ C) (Y \ C) := by
  rw [project, eLocalConn_restrict_eq, ← eLocalConn_inter_ground, eq_comm,
    ← eLocalConn_inter_ground, contract_ground]
  convert rfl using 2 <;> grind

lemma eLocalConn_project_eq_eLocalConn_contract (M : Matroid α) (X Y C : Set α) :
    (M.project C).eLocalConn X Y = (M ／ C).eLocalConn X Y := by
  rw [project, eLocalConn_restrict_eq, ← eLocalConn_inter_ground, eq_comm,
    ← eLocalConn_inter_ground, contract_ground]
  convert rfl using 2 <;> grind

lemma eLocalConn_le_eLocalConn_project_add_left (M : Matroid α) (X Y C : Set α) :
    M.eLocalConn X Y ≤ (M.project C).eLocalConn X Y + M.eLocalConn X C := by
  have hle :=
    (M.multiConn_project_add_tsum_eLocalConn_ne_eq (fun b ↦ bif b then X else Y) C false).symm.le
  grw [← le_self_add] at hle
  grw [eLocalConn, eLocalConn, hle, add_le_add_right]
  have hrw : {i : Bool | i ≠ false} = {true} := by ext; simp
  rw [tsum_congr_set_coe (f := fun x ↦ M.eLocalConn (bif x then X else Y) C) hrw,
    tsum_singleton (f := fun x ↦ M.eLocalConn (bif x then X else Y) C)]
  simp

lemma eLocalConn_le_eLocalConn_project_add_right (M : Matroid α) (X Y C : Set α) :
    M.eLocalConn X Y ≤ (M.project C).eLocalConn X Y + M.eLocalConn Y C := by
  grw [eLocalConn_comm, M.eLocalConn_le_eLocalConn_project_add_left _ _ C, eLocalConn_comm]

lemma eLocalConn_contract_le_add (M : Matroid α) (X Y C : Set α) :
    (M ／ C).eLocalConn X Y ≤ M.eLocalConn X Y + M.eRk C := by
  grw [eLocalConn_eq_multiConn, ← multiConn_project_eq_multiConn_contract,
    multiConn_project_le_multiConn_add, eLocalConn_eq_multiConn]

lemma eLocalConn_project_le_add (M : Matroid α) (X Y C : Set α) :
    (M.project C).eLocalConn X Y ≤ M.eLocalConn X Y + M.eRk C := by
  grw [eLocalConn_project_eq_eLocalConn_contract, eLocalConn_contract_le_add]

lemma eConn_restrict_le (M : Matroid α) (X R : Set α) : (M ↾ R).eConn X ≤ M.eConn X := by
  rw [eConn_eq_eLocalConn, eLocalConn_restrict_eq, eConn_eq_eLocalConn, restrict_ground_eq,
    ← eLocalConn_inter_ground_right]
  exact M.eLocalConn_mono inter_subset_left (by grind)

lemma eConn_delete_le (M : Matroid α) (X D : Set α) : (M ＼ D).eConn X ≤ M.eConn X := by
  rw [delete_eq_restrict]
  apply eConn_restrict_le

lemma eConn_contract_le (M : Matroid α) (X C : Set α) : (M ／ C).eConn X ≤ M.eConn X := by
  rw [← eConn_dual, dual_contract, ← M.eConn_dual]
  apply eConn_delete_le

lemma IsMinor.eConn_le {N : Matroid α} (hNM : N ≤m M) (X : Set α) : N.eConn X ≤ M.eConn X := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact ((M ／ C).eConn_delete_le X D).trans <| M.eConn_contract_le X C

lemma eConn_delete_eq {X D : Set α} (hDX : D ⊆ X) (hX : X ⊆ M.closure (X \ D)) :
    (M ＼ D).eConn (X \ D) = M.eConn X := by
  have hXE : X ⊆ M.E := hX.trans <| closure_subset_ground ..
  obtain ⟨I, hI⟩ := (M ＼ D).exists_isBasis (X \ D) (sdiff_subset_sdiff_left hXE)
  obtain ⟨J, hJ⟩ := (M ＼ D).exists_isBasis ((M ＼ D).E \ (X \ D)) sdiff_subset
  rw [hI.eConn_eq hJ, nullity_delete]
  · rw [delete_isBasis_iff, delete_ground, sdiff_sdiff, union_sdiff_cancel hDX] at hJ
    rw [delete_isBasis_iff] at hI
    rw [(hI.1.isBasis_closure_right.isBasis_subset (hI.1.subset.trans sdiff_subset) hX).eConn_eq
      hJ.1]
  rw [disjoint_union_left]
  exact ⟨(subset_sdiff.1 hI.subset).2, (subset_sdiff.1 (hJ.subset.trans sdiff_subset)).2⟩

lemma eConn_delete_eq_of_subset_closure (hDcl : D ⊆ M.closure X) (hDX : Disjoint X D) :
    (M ＼ D).eConn X = M.eConn (X ∪ D) := by
  wlog hXE : X ⊆ M.E generalizing X with aux
  · specialize aux (X := X ∩ M.E) (by simpa) (by grind) inter_subset_right
    rw [← eConn_inter_ground, ← M.eConn_inter_ground, delete_ground] at aux ⊢
    convert aux using 2 <;> grind
  rw [← M.eConn_delete_eq (X := X ∪ D) subset_union_right, union_sdiff_right, hDX.sdiff_eq_left]
  grw [union_sdiff_right, hDX.sdiff_eq_left, union_subset_iff, and_iff_left hDcl,
    ← M.subset_closure X]

lemma IsBasis'.eConn_delete_diff_eq (hIX : M.IsBasis' I X) : (M ＼ (X \ I)).eConn I = M.eConn X := by
  wlog hX : X ⊆ M.E generalizing X with aux
  · rw [← M.eConn_inter_ground, ← aux hIX.isBasis_inter_ground.isBasis' inter_subset_right,
      ← delete_inter_ground_eq, ← inter_sdiff_right_comm]
  rw [← M.eConn_delete_eq (show X \ I ⊆ X from sdiff_subset), sdiff_sdiff_cancel_left hIX.subset]
  rw [sdiff_sdiff_cancel_left hIX.subset]
  exact hIX.isBasis.subset_closure

lemma IsBasis.eConn_delete_diff_eq (hIX : M.IsBasis I X) : (M ＼ (X \ I)).eConn I = M.eConn X :=
  hIX.isBasis'.eConn_delete_diff_eq

lemma eConn_contract_diff_eq_eConn_project (M : Matroid α) (C X : Set α) :
    (M ／ C).eConn (X \ C) = (M.project C).eConn X := by
  rw [eConn_eq_eLocalConn, contract_ground, sdiff_sdiff_right, disjoint_sdiff_left.inter_eq,
    union_empty, sdiff_sdiff_comm, ← eLocalConn_project_eq_eLocalConn_contract_diff,
    eConn_eq_eLocalConn, project_ground]

lemma eConn_contract_eq_eConn_project (M : Matroid α) (X C : Set α) :
    (M ／ C).eConn X = (M.project C).eConn X := by
  rw [← eConn_contract_diff_eq_eConn_project, ← eConn_inter_ground, eq_comm, ← eConn_inter_ground,
    contract_ground, eq_comm, ← sdiff_inter_distrib_right, inter_sdiff_assoc]

lemma eConn_contract_eq_eConn_contract_diff (M : Matroid α) (X C : Set α) :
    (M ／ C).eConn X = (M ／ C).eConn (X \ C) := by
  rw [eConn_contract_diff_eq_eConn_project, eConn_contract_eq_eConn_project]

lemma eConn_contract_diff_le (M : Matroid α) (X C : Set α) : (M ／ C).eConn (X \ C) ≤ M.eConn X := by
  grw [← eConn_contract_eq_eConn_contract_diff, eConn_contract_le]

lemma eConn_delete_diff_le (M : Matroid α) (X D : Set α) : (M ＼ D).eConn (X \ D) ≤ M.eConn X := by
  grw [← eConn_dual, dual_delete, eConn_contract_diff_le, eConn_dual]

lemma eConn_contract_union_eq_eConn (M : Matroid α) (X C : Set α) :
    (M ／ C).eConn (X ∪ C) = (M ／ C).eConn X := by
  rw [eConn_contract_eq_eConn_contract_diff, union_sdiff_right,
    ← eConn_contract_eq_eConn_contract_diff]

lemma eConn_delete_eq_eConn_delete_diff (M : Matroid α) (X D : Set α) :
    (M ＼ D).eConn X = (M ＼ D).eConn (X \ D) := by
  rw [← eConn_dual, dual_delete, eConn_contract_eq_eConn_contract_diff, ← dual_delete, eConn_dual]

lemma eConn_eq_eConn_contract_subset_add (M : Matroid α) (hCX : C ⊆ X) :
    M.eConn X = (M ／ C).eConn (X \ C) + M.eLocalConn (M.E \ X) C := by
  rw [eConn_contract_diff_eq_eConn_project]
  wlog hC : M.Indep C generalizing C with aux
  · obtain ⟨I, hI⟩ := M.exists_isBasis' C
    rw [hI.project_eq_project,
      ← M.eLocalConn_closure_right, ← M.eLocalConn_closure_right (X := M.E \ X),
      ← hI.closure_eq_closure, eLocalConn_closure_right, eLocalConn_closure_right,
      aux (hI.subset.trans hCX) hI.indep]
  have hrw := M.multiConn_project_add_disjoint (X := fun b ↦ bif b then X else M.E \ X)
    (by simp [iUnion_bool, hC.subset_ground.trans subset_union_right])
    (by simpa [pairwise_disjoint_on_bool'] using disjoint_sdiff_right) hC
  grw [eq_comm, eConn_eq_eLocalConn, project_ground, eLocalConn_eq_multiConn,
    eConn_eq_eLocalConn, eLocalConn_eq_multiConn (Y := M.E \ X), ← hrw]
  simp only [tsum_bool, Bool.cond_false, (disjoint_sdiff_left.mono_right hCX).inter_eq,
    project_empty, Bool.cond_true, inter_eq_self_of_subset_right hCX]
  rw [← (M.project C).eLocalConn_closure_right,
    show (M.project C).closure C = (M.project C).closure ∅ by simp, eLocalConn_closure_right,
    eLocalConn_empty, add_zero]

lemma eConn_eq_eConn_contract_disjoint_add (M : Matroid α) (hdj : Disjoint X C) :
    M.eConn X = (M ／ C).eConn X + M.eLocalConn X C := by
  wlog hC : C ⊆ M.E generalizing C with aux
  · rw [← contract_inter_ground_eq, ← eLocalConn_inter_ground_right,
      ← aux (hdj.mono_right inter_subset_left) inter_subset_right]
  wlog hX : X ⊆ M.E generalizing X with aux
  · rw [← eConn_inter_ground, aux (hdj.mono_left inter_subset_left) inter_subset_right,
      eLocalConn_inter_ground_left, ← eConn_inter_ground, eq_comm, ← eConn_inter_ground,
      contract_ground, inter_assoc, inter_eq_self_of_subset_right sdiff_subset]
  rw [← M.eConn_compl X, eConn_eq_eConn_contract_subset_add _ (subset_sdiff.2 ⟨hC, hdj.symm⟩),
    sdiff_sdiff_cancel_left hX, sdiff_sdiff_comm, ← contract_ground, eConn_compl]

/-- Given a partition `(C, D)` of `M.E \ X`, the connectivity for `X` is the sum of its
connectivities in `M ／ C` and `M ＼ D`.-/
lemma eConn_eq_eConn_contract_add_eConn_delete (M : Matroid α) (hXC : Disjoint X C)
    (hXD : Disjoint X D) (hCD : Disjoint C D) (hXCD : X ∪ C ∪ D = M.E) :
    M.eConn X = (M ／ C).eConn X + (M ＼ D).eConn X := by
  convert eConn_eq_eConn_contract_disjoint_add _ hXC using 2
  rw [eConn_eq_eLocalConn, delete_ground, eLocalConn_delete_eq_of_disjoint _ hXD (by grind), ← hXCD]
  convert rfl
  grind

lemma eConn_eq_eLocalConn_add_eLocalConn_dual (M : Matroid α) (hXC : Disjoint X C)
    (hXD : Disjoint X D) (hCD : Disjoint C D) (hXCD : X ∪ C ∪ D = M.E) :
    M.eConn X = M.eLocalConn X C + M✶.eLocalConn X D := by
  rw [← M.eConn_dual]
  convert M✶.eConn_eq_eConn_contract_add_eConn_delete hXD hXC hCD.symm (by grind) using 2
  · rw [← eConn_dual, dual_contract_dual, eConn_eq_eLocalConn,
      eLocalConn_delete_eq_of_disjoint _ hXD (by grind)]
    convert rfl
    grind
  rw [eConn_eq_eLocalConn, eLocalConn_delete_eq_of_disjoint _ hXC (by grind)]
  convert rfl
  grind

lemma eConn_union_eq_of_subset_closure_subset_closure_dual {Y : Set α} (hY : Y ⊆ M.closure X)
    (hY' : Y ⊆ M✶.closure X) (hXY : Disjoint X Y) : M.eConn (X ∪ Y) + Y.encard = M.eConn X := by
  wlog hX : X ⊆ M.E generalizing X with aux
  · rw [← M.eConn_inter_ground X, ← aux (X := X ∩ M.E) (by simpa)
      (by rwa [← dual_ground, closure_inter_ground]) (by grind) inter_subset_right,
      eq_comm, ← eConn_inter_ground, show (X ∩ M.E ∪ Y) ∩ M.E = (X ∪ Y) ∩ M.E by tauto_set,
       eConn_inter_ground]
  rw [eq_comm, M.eConn_eq_eLocalConn_add_eLocalConn_dual (C := M.E \ (X ∪ Y)) (by grind) hXY
    (by grind) (by grind), add_comm, ← eLocalConn_closure_left, eLocalConn_comm,
    eLocalConn_subset _ hY', add_comm, ← eLocalConn_closure_left,
    ← union_eq_self_of_subset_right hY, ← eLocalConn_closure_left, closure_union_closure_left_eq,
    eLocalConn_closure_left, ← eConn_eq_eLocalConn, Indep.eRk_eq_encard]
  nth_grw 1 [← coindep_def, coindep_iff_subset_closure_compl, hY, ← closure_inter_ground]
  exact M.closure_subset_closure <| by grind

lemma eConn_insert_add_one_eq {e : α} (he : e ∈ M.closure X) (he' : e ∈ M✶.closure X)
    (heX : e ∉ X) : M.eConn (insert e X) + 1 = M.eConn X := by
  rw [← union_singleton, ← M.eConn_union_eq_of_subset_closure_subset_closure_dual (X := X)
    (Y := {e}) (by simpa) (by simpa) (by simpa), encard_singleton]

lemma Skew.eConn_contract_diff_eq_self (h : M.Skew X C) : (M ／ C).eConn (X \ C) = M.eConn X := by
  nth_rw 1 [← inter_union_sdiff C X, eConn_contract_eq_eConn_project, ← project_closure_eq,
    union_comm, closure_union_eq_closure_of_subset_loops _ _ h.symm.inter_subset_loops,
    project_closure_eq, ← eConn_contract_eq_eConn_project, M.eConn_eq_eConn_contract_disjoint_add
      (show Disjoint X (C \ X) from disjoint_sdiff_right), (h.mono_right sdiff_subset).eLocalConn,
      eConn_contract_eq_eConn_project, eConn_contract_eq_eConn_project,
      add_zero, ← eConn_union_eq_of_subset_loops (Y := X ∩ C), sdiff_union_inter]
  grw [h.inter_subset_loops]
  simp

lemma Skew.eConn_contract_diff_eq_self_of_skew (h : M.Skew X (C \ X))
    (h' : M.Skew (M.E \ X) (C ∩ X)) : (M ／ C).eConn (X \ C) = M.eConn X := by
  rw [M.eConn_eq_eConn_contract_disjoint_add (C := C \ X) disjoint_sdiff_right,
    h.eLocalConn, add_zero, (M ／ (C \ X)).eConn_eq_eConn_contract_subset_add (C := C ∩ X)
    inter_subset_right, contract_contract, sdiff_union_inter, sdiff_inter_self_eq_sdiff,
    contract_ground, sdiff_sdiff, sdiff_union_self, Skew.eLocalConn, add_zero]
  rw [contract_skew_iff (by grind) (by grind) h.subset_ground_right, inter_union_sdiff,
    Disjoint.inter_eq (by grind), and_iff_left (empty_subset ..)]
  convert h'.isModularPair_union_union_of_subset (Z := C \ X) (by grind [h.subset_ground_right])
    using 1 <;> grind

lemma eConn_contract_diff_eq_self_iff_skew_skew (hconn : (M ／ C).eConn (X \ C) ≠ ⊤)
    (hX : X ⊆ M.E := by grind) (hC : C ⊆ M.E := by grind) :
    (M ／ C).eConn (X \ C) = M.eConn X ↔ M.Skew X (C \ X) ∧ M.Skew (M.E \ X) (C ∩ X) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.1.eConn_contract_diff_eq_self_of_skew h.2⟩
  · rw [M.eConn_eq_eConn_contract_disjoint_add (C := C \ X) disjoint_sdiff_right] at h
    replace h := h.symm.le
    grw [← eConn_contract_le (C := C ∩ X), contract_contract, sdiff_union_inter,
      eConn_contract_eq_eConn_contract_diff, ENat.add_le_left_iff, or_iff_right hconn] at h
    rwa [← eLocalConn_eq_zero hX (by grind)]
  rw [M.eConn_eq_eConn_contract_subset_add (C := C ∩ X) inter_subset_right] at h
  replace h := h.symm.le
  grw [← (eConn_contract_le (C := C \ X)), contract_contract, inter_union_sdiff,
    sdiff_inter_self_eq_sdiff, ENat.add_le_left_iff, or_iff_right hconn] at h
  rwa [← eLocalConn_eq_zero]

/-- A version of `eConn_contract_diff_eq_self_iff_skew_skew` with the simpler but weaker assumption
that `M.eConn X ≠ ⊤`. -/
lemma eConn_contract_diff_eq_self_iff_skew_skew' (hconn : M.eConn X ≠ ⊤)
    (hX : X ⊆ M.E := by grind) (hC : C ⊆ M.E := by grind) :
    (M ／ C).eConn (X \ C) = M.eConn X ↔ M.Skew X (C \ X) ∧ M.Skew (M.E \ X) (C ∩ X) := by
  rw [eConn_contract_diff_eq_self_iff_skew_skew]
  grw [← lt_top_iff_ne_top, eConn_contract_diff_le, lt_top_iff_ne_top]
  assumption

lemma eConn_eq_eConn_delete_subset_add (M : Matroid α) (hDX : D ⊆ X) :
    M.eConn X = (M ＼ D).eConn (X \ D) + M✶.eLocalConn (M.E \ X) D := by
  rw [← M.eConn_dual, M✶.eConn_eq_eConn_contract_subset_add hDX, ← (M✶ ／ D).eConn_dual]
  simp

lemma eConn_eq_eConn_delete_disjoint_add (M : Matroid α) (hDX : Disjoint X D) :
    M.eConn X = (M ＼ D).eConn X + M✶.eLocalConn X D := by
  rw [← M.eConn_dual, M✶.eConn_eq_eConn_contract_disjoint_add hDX, ← (M✶ ／ D).eConn_dual]
  simp

lemma Coindep.delete_eConn_eq_union_iff' (hD : M.Coindep D) (hDX : Disjoint X D)
    (hX : (M ＼ D).eConn X ≠ ⊤) : (M ＼ D).eConn X = M.eConn (X ∪ D) ↔ D ⊆ M.closure X := by
  wlog hXE : X ⊆ M.E generalizing X with aux
  · rw [← closure_inter_ground, ← aux (hDX.mono_left inter_subset_left) _ inter_subset_right,
      ← eConn_inter_ground, ← (M ＼ D).eConn_inter_ground (X ∩ M.E), ← M.eConn_inter_ground,
      ← M.eConn_inter_ground (X ∩ M.E ∪ D), delete_ground]
    · convert Iff.rfl using 3
      · ext x; simp [and_assoc]
      · ext x
        simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨h, hxE⟩ ↦ ⟨h.elim (fun hx ↦ .inl hx.1) .inr, hxE⟩,
          fun ⟨h, hxE⟩ ↦ ⟨h.elim (fun hx ↦ .inl ⟨hx, hxE⟩) .inr, hxE⟩⟩
    rw [← eConn_inter_ground, delete_ground] at hX ⊢
    convert hX using 2
    ext x; simp [and_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ eConn_delete_eq_of_subset_closure h hDX⟩
  grw [M.eConn_eq_eConn_delete_subset_add (X := X ∪ D) subset_union_right, union_sdiff_right,
    hDX.sdiff_eq_left, eq_comm, ENat.add_eq_left_iff, or_iff_right hX, eLocalConn_eq_zero,
    skew_comm, hD.skew_dual_iff (by grind), union_comm, ← Set.sdiff_sdiff,
      sdiff_sdiff_cancel_left (union_subset hXE hD.subset_ground),
      union_sdiff_cancel_right hDX.inter_eq.subset] at h
  exact h

lemma Coindep.delete_eConn_eq_union_iff (hD : M.Coindep D) (hDX : Disjoint X D)
    (hX : M.eConn X ≠ ⊤) : (M ＼ D).eConn X = M.eConn (X ∪ D) ↔ D ⊆ M.closure X := by
  rw [hD.delete_eConn_eq_union_iff' hDX]
  grw [← lt_top_iff_ne_top, eConn_delete_le, lt_top_iff_ne_top]
  assumption

lemma Coindep.delete_eConn_eq_self_iff (hD : M.Coindep D) (hDX : Disjoint X D)
    (hX : M.eConn (X ∪ D) ≠ ⊤) : (M ＼ D).eConn X = M.eConn X ↔ D ⊆ M.closure (M.E \ (X ∪ D)) := by
  rw [← eConn_compl, delete_ground, ← M.eConn_compl, sdiff_sdiff_comm]
  have hDE := hD.subset_ground
  nth_rw 2 [show M.E \ X = ((M.E \ X) \ D) ∪ D by grind]
  rw [hD.delete_eConn_eq_union_iff disjoint_sdiff_left, sdiff_sdiff]
  rwa [sdiff_sdiff, eConn_compl]

lemma eConn_union_eq_eConn_contract_add (M : Matroid α) (hdj : Disjoint X C) :
    M.eConn (X ∪ C) = (M ／ C).eConn X + M.eLocalConn (M.E \ (X ∪ C)) C := by
  rw [M.eConn_eq_eConn_contract_subset_add subset_union_right,
    union_sdiff_cancel_right hdj.inter_eq.subset]

lemma eConn_le_eConn_contract_add_eLocalConn (M : Matroid α) (X C : Set α) :
    M.eConn X ≤ (M ／ C).eConn X + M.eLocalConn X C := by
  wlog hC : C ⊆ M.E generalizing C with aux
  · grw [← contract_inter_ground_eq, ← eLocalConn_inter_ground_right, aux _ inter_subset_right]
  grw [eConn_eq_eLocalConn, eConn_eq_eLocalConn, ← eLocalConn_project_eq_eLocalConn_contract,
    contract_ground, M.eLocalConn_le_eLocalConn_project_add_left X (M.E \ X) C, add_le_add_right,
    ← eLocalConn_closure_right (Y := (_ \ _) \ _), project_closure_eq_project_closure_union,
    sdiff_sdiff_comm, sdiff_union_self, ← project_closure_eq_project_closure_union,
    eLocalConn_closure_right]
  rfl

lemma eConn_union_eq_eConn_contract_add_eConn_delete (M : Matroid α) (hXY : Disjoint X Y) :
    M.eConn (X ∪ Y) = (M ／ X).eConn Y + (M ＼ Y).eConn X := by
  rw [eConn_eq_eConn_contract_subset_add _ subset_union_left, (M ＼ Y).eConn_eq_eLocalConn,
    union_sdiff_cancel_left hXY.inter_eq.subset, eq_comm, delete_ground, sdiff_sdiff, union_comm,
    delete_eq_restrict, ← eLocalConn_inter_ground_left, restrict_ground_eq,
    eLocalConn_restrict_of_subset _ (by simp) (sdiff_subset_sdiff_right subset_union_right),
    ← inter_sdiff_assoc, (hXY.mono_left inter_subset_left).sdiff_eq_left,
    eLocalConn_inter_ground_left, eLocalConn_comm]

lemma eConn_pair_eq_zero_iff (hxy : x ≠ y) (hxE : x ∈ M.E) (hyE : y ∈ M.E) :
      M.eConn {x, y} = 0 ↔ (∀ d, (M.bDual d).Parallel x y) ∨
      ((∃ d, (M.bDual d).IsLoop x) ∧ (∃ d, (M.bDual d).IsLoop y)) := by
  wlog hyx : (∃ d, (M.bDual d).IsLoop y) → (∃ d, (M.bDual d).IsLoop x) generalizing x y with aux
  · specialize aux hxy.symm hyE hxE (by grind)
    rw [pair_comm, aux, and_comm]
    simp_rw [parallel_comm (e := x)]
  wlog hxcl : ¬ M.IsColoop x generalizing M with aux
  · simp only [not_not] at hxcl
    specialize aux (M := M✶) hxE hyE (by simpa [or_comm] using hyx) hxcl.dual_isLoop.not_isColoop
    rw [← M.eConn_dual, aux]
    simp [or_comm, and_comm]
  obtain hl | hnl := M.isLoop_or_isNonloop x
  · rw [ or_iff_right (fun h ↦ False.elim <| (h false).isNonloop_left.not_isLoop hl),
      ← union_singleton, eConn_union_eq_of_subset_loops _ (by simpa),
      eConn_singleton_eq_zero_iff hyE, and_iff_right ⟨false, hl⟩, Bool.exists_bool]
    simp
  rw [not_isColoop_iff] at hxcl
  have hx : M.eConn {x} = 1 := by
    rw [Indep.eConn_eq_encard_of_coindep hnl.indep hxcl.indep, encard_singleton]
  simp only [Bool.exists_bool, bDual_false, bDual_true, dual_isLoop_iff_isColoop, hnl.not_isLoop,
    hxcl.not_isColoop, or_self, imp_false, not_or, not_isLoop_iff hyE, not_isColoop_iff hyE] at hyx
  simp only [Bool.forall_bool, bDual_false, bDual_true, Bool.exists_bool, hnl.not_isLoop,
    dual_isLoop_iff_isColoop, hxcl.not_isColoop, or_self, false_and, or_false]
  rw [parallel_comm, hyx.1.parallel_iff_mem_closure, hxcl.isNonloop_dual.parallel_iff_mem_closure]
  rw [← singleton_union, eConn_union_eq_eConn_contract_add_eConn_delete _ (by simpa), add_eq_zero,
    eConn_singleton_eq_zero_iff (by simp [hyE, hxy.symm]),
    eConn_singleton_eq_zero_iff (by simp [hxE, hxy]), contract_isLoop_iff_mem_closure,
    contract_isColoop_iff, or_iff_left (by simp [hyx.2.not_isColoop]), delete_isLoop_iff,
    or_iff_right (by simp [hnl.not_isLoop]), IsColoop, dual_delete, contract_isLoop_iff_mem_closure,
    and_iff_left (show y ∉ ({x} : Set α) from hxy.symm),
    and_iff_left (show x ∉ ({y} : Set α) from hxy)]

/-- A dependent, codependent set on at most two elements has connectivity zero. -/
lemma eConn_eq_zero_of_dep_dep {X : Set α} (hX : X.encard ≤ 2) (hd : M.Dep X) (hd' : M✶.Dep X) :
    M.eConn X = 0 := by
  have hr := (M.eRk_add_eRk_dual_eq X).ge
  grw [← ENat.add_one_le_add_one_iff, add_assoc (eRk ..), hd'.eRk_add_one_le_encard,
    add_comm (M.eRk X), ← ENat.add_one_le_add_one_iff, add_assoc (encard ..),
    hd.eRk_add_one_le_encard, add_assoc, one_add_one_eq_two] at hr
  basify
  lia

lemma eConn_insert_le_eConn_contract_add_one (M : Matroid α) (X : Set α) (e : α) :
    M.eConn (insert e X) ≤ (M ／ {e}).eConn X + 1 := by
  grw [eConn_le_eConn_contract_add_eLocalConn (C := {e}), eLocalConn_le_eRk_right,
    eRk_singleton_le, eConn_contract_eq_eConn_contract_diff, insert_sdiff_of_mem _ (by simp),
      ← eConn_contract_eq_eConn_contract_diff]

lemma eConn_insert_le_eConn_delete_add_one (M : Matroid α) (X : Set α) (e : α) :
    M.eConn (insert e X) ≤ (M ＼ {e}).eConn X + 1 := by
  grw [← eConn_dual, eConn_insert_le_eConn_contract_add_one, ← dual_delete, eConn_dual]

lemma eConn_le_eConn_contract_singleton_add_one (M : Matroid α) (X : Set α) (e : α) :
    M.eConn X ≤ (M ／ {e}).eConn X + 1 := by
  grw [eConn_le_eConn_contract_add_eLocalConn (C := {e}), eLocalConn_le_eRk_right,
    eRk_singleton_le]

lemma eConn_le_eConn_delete_singleton_add_one (M : Matroid α) (X : Set α) (e : α) :
    M.eConn X ≤ (M ＼ {e}).eConn X + 1 := by
  grw [← eConn_dual, eConn_le_eConn_contract_singleton_add_one _ _ e, ← eConn_dual,
    dual_contract_dual]

/-- Note : the lemma below is true with either `C ⊆ X` or `Disjoint C X` as a hypothesis,
but not with both hypotheses removed, even if we insist that `X, C ⊆ M.E`.
A counterexample is the direct sum of two parallel pairs, where `C` is one pair,
and `X` is a transversal of the two. The versions with cardinality and rank are
true unconditionally. -/
lemma eConn_le_eConn_contract_add_eConn_of_subset (M : Matroid α) (hCX : C ⊆ X) :
    M.eConn X ≤ (M ／ C).eConn (X \ C) + M.eConn C := by
  grw [eConn_eq_eConn_contract_subset_add _ hCX, ← (M.delete_isMinor (X \ C)).eConn_le,
    (M ＼ _).eConn_eq_eLocalConn, delete_ground, sdiff_sdiff, sdiff_union_of_subset hCX,
    eLocalConn_comm, eLocalConn_delete_eq_of_disjoint _ disjoint_sdiff_right (by grind)]

lemma eConn_le_eConn_contract_add_eConn_of_disjoint (M : Matroid α) (hdj : Disjoint X C) :
    M.eConn X ≤ (M ／ C).eConn X + M.eConn C := by
  grw [eConn_eq_eConn_contract_disjoint_add _ hdj, M.eConn_eq_eLocalConn, eLocalConn_comm,
  ← eLocalConn_inter_ground_right, eLocalConn_mono_right _ _ (show X ∩ M.E ⊆ M.E \ C by grind)]

lemma eConn_le_eConn_delete_add_eConn_of_subset (M : Matroid α) (hDX : D ⊆ X) :
    M.eConn X ≤ (M ＼ D).eConn (X \ D) + M.eConn D := by
  grw [← dual_contract_dual, eConn_dual, ← M.eConn_dual,
    ← eConn_le_eConn_contract_add_eConn_of_subset _ hDX, eConn_dual]

lemma eConn_le_eConn_delete_add_eConn_of_disjoint (M : Matroid α) (hdj : Disjoint X D) :
    M.eConn X ≤ (M ＼ D).eConn X + M.eConn D := by
  grw [← dual_contract_dual, eConn_dual, ← M.eConn_dual,
    ← eConn_le_eConn_contract_add_eConn_of_disjoint _ hdj, eConn_dual]

lemma eConn_le_eConn_contract_add_eRk (M : Matroid α) (X C : Set α) :
    M.eConn X ≤ (M ／ C).eConn X + M.eRk C := by
  grw [M.eConn_le_eConn_contract_add_eLocalConn X C, eLocalConn_le_eRk_right]

lemma eConn_le_eConn_contract_add_encard (M : Matroid α) (X C : Set α) :
    M.eConn X ≤ (M ／ C).eConn X + C.encard := by
  grw [eConn_le_eConn_contract_add_eRk _ X C, eRk_le_encard]

lemma eConn_le_eConn_delete_add_encard (M : Matroid α) (X D : Set α) :
    M.eConn X ≤ (M ＼ D).eConn X + D.encard := by
  grw [← eConn_dual, ← (M ＼ D).eConn_dual, dual_delete, eConn_le_eConn_contract_add_encard]

lemma eConn_delete_le_eConn_contract_add (M : Matroid α) (X Y : Set α) :
    (M ＼ Y).eConn X ≤ (M ／ Y).eConn X + M.eConn Y := by
  grw [← eConn_inter_ground, eConn_delete_le,
    eConn_le_eConn_contract_add_eConn_of_disjoint (C := Y) _ (by rw [delete_ground]; grind),
    ← (M ／ Y).eConn_inter_ground X, delete_ground, contract_ground]

lemma eConn_contract_le_eConn_delete_add (M : Matroid α) (X Y : Set α) :
    (M ／ Y).eConn X ≤ (M ＼ Y).eConn X + M.eConn Y := by
  rw [← dual_delete_dual, ← M.dual_contract_dual, ← M.eConn_dual, eConn_dual, eConn_dual]
  apply eConn_delete_le_eConn_contract_add

/-- Contracting a subset of `Y` that is skew to `X` doesn't change the local connectivity
between `X` and `Y`. -/
lemma eLocalConn_contract_right_skew_left' {C Y : Set α} (hXC : M.Skew X C) (hCY : C ⊆ Y) :
    (M ／ C).eLocalConn X (Y \ C) = M.eLocalConn X Y := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  have hI' : (M ／ C).IsBasis' I X := by
    have hI' := hI.isBase_restrict.isBasis_ground.isBasis'
    rwa [← hXC.symm.contract_restrict_eq, restrict_ground_eq, isBasis'_restrict_iff, inter_self,
      and_iff_left hI.subset] at hI'
  rw [hI.eLocalConn_eq_nullity_project_right, hI'.eLocalConn_eq_nullity_project_right,
    nullity_project_eq_nullity_contract, contract_contract, union_sdiff_cancel hCY,
    nullity_project_eq_nullity_contract]

lemma eLocalConn_contract_skew_union {C : Set α} (h : M.Skew (X ∪ Y) C) :
    (M ／ C).eLocalConn X Y = M.eLocalConn X Y := by
  rw [← (M ／ C).eLocalConn_restrict_of_subset subset_union_left subset_union_right,
    h.symm.contract_restrict_eq,
    eLocalConn_restrict_of_subset _ subset_union_left subset_union_right]

lemma eLocalConn_le_dual_eRelRk (M : Matroid α) (hXY : Disjoint X Y) :
    M.eLocalConn X Y ≤ M✶.eRelRk (M.E \ (X ∪ Y)) (M.E \ Y) := by
  wlog hXE : X ⊆ M.E ∧ Y ⊆ M.E generalizing X Y with aux
  · grw [← M.eLocalConn_inter_ground, aux (by grind) (by grind)]
    convert rfl.le using 2 <;> grind
  set D := M.E \ (X ∪ Y) with hD
  have hY : Y = (M ＼ D).E \ X := by grind
  have hD' : M.E \ D = X ∪ Y := by grind
  nth_rw 1 [eRelRk_eq_eRk_diff_contract,
    ← eLocalConn_delete_eq_of_disjoint (D := D) _ (by grind) (by grind), hY,
    ← eConn_eq_eLocalConn, ← eConn_dual, dual_delete, sdiff_sdiff_comm, hY, delete_ground,
     sdiff_sdiff_cancel_left (by grind)]
  grw [eConn_le_eRk ..]

/-- The right-hand side of the generalized Bixby-Coullard inequality is minor monotone.
Required to reduce the proof to the finite case. -/
private lemma monotone_rhs_aux {P Q X : Set α} :
    Monotone (fun N : Matroid α ↦ (N ／ X).eConn P + (N ＼ X).eConn Q + N.eConn X) := by
  rintro N M (hNM : N ≤m M)
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  simp only
  have hmin1 : M ／ C ＼ D ／ X ≤m M ／ (X \ D) ＼ (X ∩ D) := by
    rw [contract_delete_contract']
    refine IsMinor.delete_isMinor_delete_of_subset ?_ inter_subset_right ?_
    · exact contract_isMinor_of_subset _ subset_union_right
    grind [contract_ground]

  have hmin2 : M ／ C ＼ D ＼ X ≤m M ＼ (X \ C) ／ (X ∩ C) := by
    rw [delete_delete, contract_delete_comm']
    refine IsMinor.contract_isMinor_contract_of_subset ?_ inter_subset_right ?_
    · exact (delete_isRestriction_of_subset _ (by grind)).isMinor
    grind [delete_ground]
  have hmin3 : M ／ C ＼ D ≤m M ／ (X ∩ C) ＼ (X ∩ D) :=
    (contract_isMinor_of_subset _ inter_subset_right).delete_isMinor_delete_of_subset
       inter_subset_right (by grind [contract_ground])
  grw [hmin1.eConn_le, hmin2.eConn_le, eConn_delete_le_eConn_contract_add,
    contract_contract, sdiff_union_inter, eConn_contract_le_eConn_delete_add _ _ (X ∩ C),
      delete_delete, sdiff_union_inter, hmin3.eConn_le, ← add_assoc,
      add_right_comm (c := (M ＼ X).eConn Q), add_assoc, add_assoc]
  convert rfl.le
  nth_rw 1 [← sdiff_union_inter X D, M.eConn_union_eq_eConn_contract_add_eConn_delete
    disjoint_sdiff_inter]
  convert rfl
  rw [← sdiff_union_inter (X \ D) C, union_comm,
    eConn_union_eq_eConn_contract_add_eConn_delete _ disjoint_sdiff_inter.symm,
    delete_delete, show (X \ D) ∩ C = X ∩ C by grind, show X ∩ D ∪ (X \ D) \ C = X \ C by grind,
    add_comm, contract_delete_comm _ (by grind), ← eConn_inter_ground, eq_comm,
    ← eConn_inter_ground, contract_ground, delete_ground]
  convert rfl using 3
  grind

/-- A three-set generalization of the Bixby-Coullard inequality for `ℕ∞` -/
theorem eConn_inter_add_eConn_union_union_le (M : Matroid α) (hC : Disjoint C X)
    (hD : Disjoint D X) :
    M.eConn (C ∩ D) + M.eConn (X ∪ C ∪ D) ≤ (M ／ X).eConn C + (M ＼ X).eConn D + M.eConn X := by
  by_contra! hlt
  set g := fun (N : Matroid α) ↦ (N ／ X).eConn C + (N ＼ X).eConn D + N.eConn X with hg
  obtain ⟨N, hNM, hNfin, hN⟩ := stronglyPreservable_eConn.exists_finite_counterexample_of_lt_sum M g
    (monotone_rhs_aux ..) (fun b ↦ bif b then C ∩ D else X ∪ C ∪ D) (by simpa)
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Bool.cond_true, Finset.sum_singleton, Bool.cond_false, g, ← cast_conn_eq,
    ← Nat.cast_add, ENat.natCast_lt_natCast] at hN
  exact (N.nConn_inter_add_conn_union_union_le hC hD).not_gt hN

/-- The Bixby-Coullard inequality for `ℕ∞` -/
theorem eConn_inter_add_eConn_insert_union_le (M : Matroid α) (heC : e ∉ C) (heD : e ∉ D) :
    M.eConn (C ∩ D) + M.eConn (insert e (C ∪ D)) ≤ (M ／ {e}).eConn C + (M ＼ {e}).eConn D + 1 := by
  grw [← singleton_union, ← union_assoc, M.eConn_inter_add_eConn_union_union_le (by simpa)
    (by simpa), eConn_le_encard _ {e}, encard_singleton]

lemma IsMinor.isRestriction_of_eConn_eq_zero {N} (hN : N ≤m M) (hN0 : M.eConn N.E = 0) :
    N ≤r M := by
  rw [eConn_eq_zero_iff_skew_compl hN.subset] at hN0
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hN.exists_eq_contract_delete_disjoint
  rw [contract_delete_comm _ hCD, (contract_eq_delete_iff_skew_compl _).2]
  · simp
  · suffices M.Skew C ((M.E \ C) \ D) by simpa [delete_ground, sdiff_sdiff_comm, skew_delete_iff,
      hCD, disjoint_sdiff_left, and_self, and_true]
    exact hN0.symm.mono (by grind) <| by grind
  grind

/-- If `X` is separating, and `N.E ⊆ X ⊆ N'.E` for minors `N` and `N'` of `M`, then `N ≤m N'`. -/
lemma IsMinor.isMinor_of_eConn_eq_zero {N N' : Matroid α} (hNM : N ≤m M) (hN'M : N' ≤m M)
    (hN : N.E ⊆ X) (hN' : X ⊆ N'.E) (hX : M.eConn X = 0) : N ≤m N' := by
  obtain ⟨N₁, hNN₁, hN₁M, hN₁E⟩ := hNM.exists_isMinor_of_subset_subset hN (hN'.trans hN'M.subset)
  have hN₁ : N₁ ≤r M := hN₁M.isRestriction_of_eConn_eq_zero (by simpa [hN₁E])
  have hN₁' := ((N'.restrict_isRestriction X).isMinor.trans hN'M).isRestriction_of_eConn_eq_zero
    (by simpa)
  rw [hN₁.eq_of_isRestriction_of_ground_eq hN₁' (by simpa)] at hNN₁
  exact hNN₁.trans <| restrict_isMinor _ hN'

lemma eConn_eq_zero_of_contract_eq_delete (h : M ／ X = M ＼ X) : M.eConn X = 0 := by
  wlog hXE : X ⊆ M.E generalizing X with aux
  · rw [← eConn_inter_ground, aux (by simpa) inter_subset_right]
  rw [contract_eq_delete_iff_skew_compl] at h
  rw [M.eConn_eq_eLocalConn, h.eLocalConn]

lemma contract_eq_delete_of_eConn_eq_zero (h : M.eConn X = 0) : M ／ X = M ＼ X := by
  wlog hXE : X ⊆ M.E generalizing X with aux
  · rw [← contract_inter_ground_eq, aux (by simpa) inter_subset_right, delete_inter_ground_eq]
  rwa [contract_eq_delete_iff_skew_compl, ← eLocalConn_eq_zero, ← eConn_eq_eLocalConn]

@[simp]
lemma restrict_eConn_self (M : Matroid α) (X : Set α) : (M ↾ X).eConn X = 0 := by
  convert (M ↾ X).eConn_ground
  rfl

lemma IsRkFinite.eConn_eq_zero_of_eRk_delete_le_eRk_contract (h : M.IsRkFinite (M.E \ X))
    (hr : (M ＼ X).eRank ≤ (M ／ X).eRank) : M.eConn X = 0 := by
  have hfin : (M ＼ X).RankFinite := by
    rw [← eRank_lt_top_iff, ← eRk_ground, delete_ground, delete_eRk_eq _ disjoint_sdiff_left]
    exact h.eRk_lt_top
  exact M.eConn_eq_zero_of_contract_eq_delete <| (M.contract_quotient_delete X).eq_of_eRank_ge' hr

lemma IsRankFinite.eConn_eq_zero_of_eRk_dual_le_dual_restrict_eRank (hX : M✶.IsRkFinite X)
    (h : M✶.eRk X ≤ (M ↾ X)✶.eRank) (hXE : X ⊆ M.E := by grind) : M.eConn X = 0 := by
  rw [← eRank_restrict, ← delete_compl, ← delete_compl, dual_delete, dual_ground] at h
  have hc := IsRkFinite.eConn_eq_zero_of_eRk_delete_le_eRk_contract ?_ h
  · simpa using hc
  simpa [inter_eq_self_of_subset_right hXE]

end Pair
