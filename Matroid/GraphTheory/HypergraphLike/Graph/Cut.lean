module

public import Matroid.GraphTheory.HypergraphLike.Cut
public import Matroid.GraphTheory.HypergraphLike.Hierarchy.GraphLike
public import Matroid.ForMathlib.Data.Set.Decomposition

@[expose] public section

open Set symmDiff

namespace HypergraphLike

variable {V I E Gr Gr₂ : Type*} {G : Gr} {H : Gr₂} [HypergraphLike V I E G] [GraphLike G]
  [HypergraphLike V I E H] [GraphLike H] {S T : Set V} {F B : Set E} {e : E} {u v : V}

lemma IsLink.mem_edgeCut_iff (h : IsLink G e u v) :
    e ∈ δ(G, S) ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  simp only [mem_edgeCut, h.incVerts_eq, Set.Nonempty, mem_inter_iff, mem_sdiff,
    mem_insert_iff, mem_singleton_iff]
  grind

lemma edgeCut_symmDiff (G : Gr) [HypergraphLike V I E G] [GraphLike G] (S T : Set V) :
    δ(G, S ∆ T) = δ(G, S) ∆ δ(G, T) := by
  ext e
  by_cases he : e ∈ E(G)
  · obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
    simp only [Set.mem_symmDiff, h.mem_edgeCut_iff]
    tauto
  have h (A : Set V) : e ∉ δ(G, A) := fun h ↦ he (edgeCut_subset G A h)
  simp [Set.mem_symmDiff, h]

lemma IsEdgeCut.symmDiff (hF : IsEdgeCut G F) (hB : IsEdgeCut G B) : IsEdgeCut G (F ∆ B) := by
  obtain ⟨S, rfl⟩ := hF
  obtain ⟨T, rfl⟩ := hB
  exact ⟨S ∆ T, edgeCut_symmDiff G S T⟩

lemma IsSubgraph.edgeCut_eq_inter_of_graphLike (hHG : IsSubgraph H G) :
    δ(H, S) = E(H) ∩ δ(G, S) := by
  apply hHG.edgeCut_eq_inter
  intro e he
  obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
  exact h.incVerts_eq.trans (h.monoSubgraph hHG).incVerts_eq.symm

lemma IsEdgeCut.sdiff_of_subset (hF : IsEdgeCut G F) (hB : IsEdgeCut G B) (hBF : B ⊆ F) :
    IsEdgeCut G (F \ B) := by
  simpa only [symmDiff_of_ge hBF] using hF.symmDiff hB

lemma IsEdgeCut.exists_isBond_subset_mem (hF : IsEdgeCut G F) (he : e ∈ F) :
    ∃ B ⊆ F, IsBond G B ∧ e ∈ B :=
  Set.exists_minimal_nonempty_subset_mem (𝓕 := {F | IsEdgeCut G F})
    (fun _ _ ↦ IsEdgeCut.sdiff_of_subset) (fun C hs hc hn ↦
      IsEdgeCut.sInter_of_directedOn hs (show IsChain (· ≥ ·) C from hc.symm).directedOn hn) hF he

lemma IsEdgeCut.exists_isBond_of_nonempty (hF : IsEdgeCut G F) (hne : F.Nonempty) :
    ∃ B ⊆ F, IsBond G B := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨B, hBF, hB, _⟩ := hF.exists_isBond_subset_mem he
  exact ⟨B, hBF, hB⟩

lemma IsEdgeCut.disjoint_union_isBond (hF : IsEdgeCut G F) :
    ∃ C : Set (Set E), C.PairwiseDisjoint id ∧ ⋃₀ C = F ∧ ∀ B ∈ C, IsBond G B :=
  Set.exists_pairwiseDisjoint_sUnion_eq (𝓕 := {F | IsEdgeCut G F})
    (fun _ _ ↦ IsEdgeCut.sdiff_of_subset) (fun C hs hc hn ↦
      IsEdgeCut.sInter_of_directedOn hs (show IsChain (· ≥ ·) C from hc.symm).directedOn hn) hF

end HypergraphLike
