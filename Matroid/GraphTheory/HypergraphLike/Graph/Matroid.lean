module

public import Matroid.GraphTheory.HypergraphLike.Graph.Cut
public import Matroid.GraphTheory.HypergraphLike.Join
public import Matroid.Binary.SymmDiff

@[expose] public section

open Set

namespace HypergraphLike

variable {V I E Gr : Type*} (G : Gr) [HypergraphLike V I E G] [GraphLike G] {B C J : Set E}


noncomputable def finiteCycleMatroid (G : Gr) [HypergraphLike V I E G] [GraphLike G] : Matroid E :=
  Matroid.ofSymmDiff E(G) {F | IsTJoin G ∅ F} (fun _ _ hF hD _ _ ↦ hF.empty_symmDiff hD)

instance : (finiteCycleMatroid G).Finitary := inferInstanceAs (Matroid.ofSymmDiff ..).Finitary

@[simp] lemma finiteCycleMatroid_E : (finiteCycleMatroid G).E = E(G) := rfl

lemma finiteCycleMatroid_isCircuit : (finiteCycleMatroid G).IsCircuit C ↔
    Minimal (fun F ↦ IsTJoin G ∅ F ∧ F.Nonempty) C ∧ C.Finite := by
  rw [finiteCycleMatroid, Matroid.ofSymmDiff_isCircuit]
  exact ⟨And.right, fun h ↦ ⟨h.1.prop.1.1, h⟩⟩

lemma finiteCycleMatroid_indep :
    (finiteCycleMatroid G).Indep J ↔ J ⊆ E(G) ∧ ∀ F ⊆ J, IsTJoin G ∅ F → F.Finite → F = ∅ :=
  Matroid.ofSymmDiff_indep ..

lemma finiteCycleMatroid_representable : (finiteCycleMatroid G).Representable (ZMod 2) :=
  Matroid.ofSymmDiff_representable ..

noncomputable def finiteBondMatroid : Matroid E :=
  Matroid.ofSymmDiff E(G) {F | IsEdgeCut G F} (fun _ _ hF hD _ _ ↦ hF.symmDiff hD)

instance : (finiteBondMatroid G).Finitary := inferInstanceAs (Matroid.ofSymmDiff ..).Finitary

@[simp] lemma finiteBondMatroid_E : (finiteBondMatroid G).E = E(G) := rfl

@[simp] lemma finiteBondMatroid_isCircuit :
    (finiteBondMatroid G).IsCircuit B ↔ IsBond G B ∧ B.Finite := by
  rw [finiteBondMatroid, Matroid.ofSymmDiff_isCircuit]
  exact ⟨And.right, fun h ↦ ⟨h.1.isEdgeCut.subset, h⟩⟩

lemma finiteBondMatroid_indep :
    (finiteBondMatroid G).Indep J ↔ J ⊆ E(G) ∧ ∀ B ⊆ J, IsBond G B → B.Infinite := by
  rw [Matroid.indep_iff_forall_subset_not_isCircuit', and_comm]
  simp only [finiteBondMatroid_E, finiteBondMatroid_isCircuit, not_and]
  rfl

lemma finiteBondMatroid_representable : (finiteBondMatroid G).Representable (ZMod 2) :=
  Matroid.ofSymmDiff_representable ..

end HypergraphLike
