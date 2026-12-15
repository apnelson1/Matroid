module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Matroid.GraphTheory.Graph.Connected.Set.Defs
public import Matroid.GraphTheory.Graph.Finite

import Matroid.GraphTheory.Graph.Connected.Menger

@[expose] public section

open Set Function Nat WList

variable {α β : Type*} {G : Graph α β} {T I J K : Set α}

namespace Graph

/-! ### Strict gammoid (cut-based interface) -/

/-- Cut-based strict gammoid independence with named fields.

`subset_ground` + `finite` allow us to use `Set.ncard` for cardinalities of subsets.
`fully_conn` states: every `I`–`T` vertex cut has size at least `|I|`. -/
@[mk_iff]
structure GammoidIndep (G : Graph α β) (T I : Set α) : Prop where
  subset_ground : I ⊆ V(G)
  finite : I.Finite
  fully_conn : G.SetConnGE T I I.ncard

lemma GammoidIndep.fully_conn_of_subset (h : G.GammoidIndep T I) (hJI : J ⊆ I) :
    G.SetConnGE T J J.ncard :=
  fun _ hKJ ↦ h.fully_conn.right_bound_anti h.finite hJI hKJ

lemma gammoidIndep_empty (G : Graph α β) (T : Set α) : G.GammoidIndep T (∅ : Set α) := by
  constructor <;> simp

lemma GammoidIndep.subset (h : G.GammoidIndep T I) (hJI : J ⊆ I) : G.GammoidIndep T J :=
  ⟨hJI.trans h.subset_ground, h.finite.subset hJI,
  fun _ hKJ ↦ h.fully_conn.right_bound_anti h.finite hJI hKJ⟩

lemma GammoidIndep.eq_of_superset (h : G.GammoidIndep T I) (hIT : T ⊆ I) : T = I := by
  have := h.fully_conn_of_subset (refl _) (C := T) <| by
    have := G.left_isSetCut T I
    rwa [inter_eq_right.mpr (hIT.trans h.subset_ground)] at this
  rw [h.finite.cast_ncard_eq] at this
  exact (h.finite.subset hIT).eq_of_subset_of_encard_le hIT this

lemma gammoidIndep_self (G : Graph α β) (hfin : T.Finite) : G.GammoidIndep T (V(G) ∩ T) where
  subset_ground := inter_subset_left
  finite := hfin.subset inter_subset_right
  fully_conn := G.setConnGE_self (hfin.subset inter_subset_right) inter_subset_left
    |>.subset inter_subset_right (refl _)

/-! ### Bridging to Menger (internal, finite graphs) -/

lemma GammoidIndep.exists_setEnsemble [G.Finite] (h : G.GammoidIndep T I) :
    ∃ A : G.SetEnsemble, A.between I T ∧ A.paths.encard = I.ncard := by
  have hconn := h.fully_conn.symm.vertexSet_inter_right
  obtain ⟨A, hA, hAcard⟩ := (Menger'sTheorem_set h.subset_ground inter_subset_left I.ncard).1 hconn
  rw [A.between_vertexSet_inter_right_iff] at hA
  exact ⟨A, hA, hAcard⟩

lemma setConnGE_of_exists_setEnsemble [G.Finite]
    (hA : ∃ A : G.SetEnsemble, A.between I T ∧ A.paths.encard = I.ncard) :
    G.SetConnGE I T I.ncard := by
  obtain ⟨A, hA, hAcard⟩ := hA
  rw [← A.between_vertexSet_inter_right_iff, ← A.between_vertexSet_inter_left_iff] at hA
  have := (Menger'sTheorem_set inter_subset_left inter_subset_left I.ncard).2 ⟨A, hA, hAcard⟩
  rwa [setConnGE_vertexSet_inter_left_iff, setConnGE_vertexSet_inter_right_iff] at this

/-! ### Restricting a linkage by start vertices (internal helper) -/

namespace SetEnsemble

open Set WList

variable {α β : Type*} {G : Graph α β} {A : G.SetEnsemble} {S T I : Set α} {P : WList α β}

/-- Keep only those paths of `A` whose first vertex lies in `I`. -/
def restrictFirst (A : G.SetEnsemble) (I : Set α) : G.SetEnsemble where
  paths := {P | P ∈ A.paths ∧ P.first ∈ I}
  disjoint _ hP _ hQ hne := A.disjoint hP.1 hQ.1 hne
  valid _ hP := A.valid hP.1

lemma restrictFirst_between (hA : A.between S T) : (A.restrictFirst I).between (S ∩ I) T := by
  intro P hP
  have hPT : G.IsPathFrom S T P := hA hP.1
  refine hPT.subset_left (S₀ := S ∩ I) inter_subset_left ⟨hPT.first_mem, hP.2⟩

lemma image_first_restrictFirst (A : G.SetEnsemble) (I : Set α) :
    first '' (A.restrictFirst I).paths = (first '' A.paths) ∩ I := by
  ext x
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨?_, hP.2⟩
    exact ⟨P, hP.1, rfl⟩
  rintro ⟨⟨P, hP, rfl⟩, hxI⟩
  exact ⟨P, ⟨hP, hxI⟩, rfl⟩

lemma image_first_restrictFirst_eq (hI : I ⊆ first '' A.paths) :
    first '' (A.restrictFirst I).paths = I := by
  simp [image_first_restrictFirst, inter_eq_right.mpr hI]

end SetEnsemble

/-! ### Augmentation and the strict gammoid matroid -/

/-- Augmentation for strict gammoid independence (Perfect 1968 / Mason 1972). -/
lemma GammoidIndep.augment {B : Set α} (hI : G.GammoidIndep T I) (hB : G.GammoidIndep T B)
    (hlt : I.ncard < B.ncard) : ∃ x ∈ B \ I, G.GammoidIndep T (insert x I) := by
  by_contra! hno
  have hpt : ∀ x ∈ B \ I, G.setConnectivity T (insert x I) ≤ I.ncard := by
    intro x hx
    have hlt_conn : G.setConnectivity T (insert x I) < (insert x I).ncard := by
      rw [← not_le, ← setConnGE_iff_le_setConnectivity]
      exact fun hconn ↦
        hno x hx ⟨insert_subset (hB.subset_ground hx.1) hI.subset_ground, hI.finite.insert x, hconn⟩
    rw [ncard_insert_of_notMem hx.2 hI.finite, Nat.cast_add, Nat.cast_one] at hlt_conn
    exact Order.le_of_lt_add_one hlt_conn
  have hS : ∀ S, S.Finite → S ⊆ B \ I → G.setConnectivity T (I ∪ S) ≤ I.ncard := by
    intro S hSfin
    refine Set.Finite.induction_on S hSfin ?_ ?_
    · intro _
      rw [union_empty, hI.finite.cast_ncard_eq]
      exact (G.setConnectivity_le_inter_right_encard T I).trans_eq
        (congrArg Set.encard (inter_eq_right.mpr hI.subset_ground))
    · intro x S _ _ ih hSB
      have hle1 : G.setConnectivity T (I ∪ S) ≤ I.ncard := ih ((subset_insert x S).trans hSB)
      have hle2 : G.setConnectivity T (insert x I) ≤ I.ncard := hpt x (hSB (mem_insert x S))
      have hI_le : (I.ncard : ℕ∞) ≤ G.setConnectivity T ((I ∪ S) ∩ insert x I) :=
        ((setConnGE_iff_le_setConnectivity T I I.ncard).1 hI.fully_conn).trans
          (setConnectivity_right_mono (subset_inter subset_union_left (subset_insert x I)))
      have hEq : I ∪ insert x S = (I ∪ S) ∪ insert x I := by
        ext v; simp only [mem_union, mem_insert_iff]; tauto
      have hsum : G.setConnectivity T (I ∪ insert x S) + (I.ncard : ℕ∞) ≤
          (I.ncard : ℕ∞) + I.ncard := by
        rw [hEq]
        exact (add_le_add le_rfl hI_le).trans
          ((G.setConnectivity_union_add_inter_le T (I ∪ S) (insert x I)).trans
            (add_le_add hle1 hle2))
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top I.ncard)).mp hsum
  have hBle : (B.ncard : ℕ∞) ≤ I.ncard :=
    ((setConnGE_iff_le_setConnectivity T B B.ncard).1 hB.fully_conn).trans <|
      (setConnectivity_right_mono (by rw [union_sdiff_self]; exact subset_union_right)).trans
        (hS (B \ I) hB.finite.sdiff Subset.rfl)
  exact not_lt_of_ge (Nat.cast_le.mp hBle) hlt

variable (G) in
/-- `IndepMatroid` presentation of the strict gammoid (finite graph). -/
def gammoidIndepMatroid (T : Set α) [G.Finite] : IndepMatroid α :=
  IndepMatroid.ofFinite G.vertexSet_finite (G.GammoidIndep T)
    (Graph.gammoidIndep_empty G T)
    (fun _ _ hJ hIJ ↦ hJ.subset hIJ)
    (fun _ _ hI hJ hlt ↦ by
      obtain ⟨e, ⟨heJ, heI⟩, he⟩ := hI.augment hJ hlt
      exact ⟨e, heJ, heI, he⟩)
    (fun _ hI ↦ hI.subset_ground)

variable (G) in
/-- The ground set of `G.gammoidIndepMatroid T` is `V(G)`. -/
@[simp]
lemma gammoidIndepMatroid_E (T : Set α) [G.Finite] :
    (G.gammoidIndepMatroid T).E = V(G) := by
  simp only [gammoidIndepMatroid, IndepMatroid.ofFinite_E]

variable (G) in
/-- Independence in `G.gammoidIndepMatroid T` is `G.GammoidIndep T`. -/
@[simp]
lemma gammoidIndepMatroid_indep_iff (T I : Set α) [G.Finite] :
    (G.gammoidIndepMatroid T).Indep I ↔ G.GammoidIndep T I := by
  simp only [gammoidIndepMatroid, IndepMatroid.ofFinite_indep]

variable (G) in
/-- Strict gammoid matroid on `V(G)` (finite graph). -/
def gammoid (T : Set α) [G.Finite] : Matroid α :=
  (Graph.gammoidIndepMatroid (G := G) T).matroid

variable (G) in
/-- The ground set of the strict gammoid `G.gammoid T` is `V(G)`. -/
@[simp]
lemma gammoid_E (T : Set α) [G.Finite] :
    (G.gammoid T).E = V(G) := by
  simp only [gammoid, IndepMatroid.matroid_E, gammoidIndepMatroid_E]

variable (G) in
/-- Independence in the strict gammoid `G.gammoid T` is `G.GammoidIndep T`. -/
@[simp]
lemma gammoid_indep_iff (T I : Set α) [G.Finite] :
    (G.gammoid T).Indep I ↔ G.GammoidIndep T I := by
  simp only [gammoid, IndepMatroid.matroid_Indep, gammoidIndepMatroid_indep_iff]

/-- The strict gammoid of a finite graph is a finite matroid. -/
instance gammoid_finite (G : Graph α β) (T : Set α) [G.Finite] : (G.gammoid T).Finite :=
  ⟨by rw [gammoid_E]; exact G.vertexSet_finite⟩

end Graph
