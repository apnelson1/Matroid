module

public import Matroid.GraphTheory.GraphTopology.Defs

import Matroid.GraphTheory.GraphTopology.Basic
import Matroid.MiniTauCeti.JCT.Topology.Circuit.Compact
import Matroid.MiniTauCeti.JCT.Topology.Circuit.Topology
import Matroid.MiniTauCeti.JCT.Topology.CompactConnected
import Matroid.MiniTauCeti.JCT.Topology.Order
import Matroid.MiniTauCeti.JCT.Topology.SeparatedUnion

@[expose] public section

open Set Topology Function Set.Notation

namespace GraphLike

variable {X : Type*} [TopologicalSpace X] {G : GraphLike X} {e K : Set X} {C F : Set (Set X)}

theorem closure_diff_subset_vertexSet_of_isCircuit (hK : IsCircuit K) (hKG : K ⊆ G.carrier) :
    closure (G.carrier ↓∩ K) \ (G.carrier ↓∩ K) ⊆ G.carrier ↓∩ V(G) := by
  rintro x ⟨hxcl, h⟩
  contrapose h
  rw [← isCircuit_preimage_subtypeVal_iff hKG] at hK
  obtain ⟨e, he, hxe⟩ := G.exists_edge_of_mem x.prop h
  obtain ⟨f, hopen, hrange⟩ := G.exists_isOpenEmbedding_edgeInterior he
  obtain ⟨t, rfl⟩ := hrange.symm ▸ (show x ∈ G.carrier ↓∩ G.edgeInterior e from hxe)
  have ht : t ∈ closure (f ⁻¹' (G.carrier ↓∩ K)) :=
    hopen.isOpenMap.preimage_closure_subset_closure_preimage hxcl
  rwa [(hK.isClosed_preimage_of_isOpenEmbedding hopen).closure_eq] at ht

theorem isCompact_of_isCircuit_subset (hG : IsCompact G.carrier) (hK : IsCircuit K)
    (hKG : K ⊆ G.carrier) : IsCompact K := by
  rw [isCompact_iff_compactSpace] at hG
  have hK' : IsCircuit (G.carrier ↓∩ K) := (isCircuit_preimage_subtypeVal_iff hKG).mpr hK
  have hc := hK'.isCompact_of_closure_diff_subset isClosed_closure.isCompact G.isClosed
    G.isTotallySeparated.isTotallyDisconnected (G.closure_diff_subset_vertexSet_of_isCircuit hK hKG)
  simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hKG] using
    hc.image continuous_subtypeVal

theorem edge_subset_of_isCircuit (hK : IsCircuit K) (hKG : K ⊆ G.carrier) (he : e ∈ E(G))
    (hne : (K ∩ G.edgeInterior e).Nonempty) : e ⊆ K := by
  rw [← isCircuit_preimage_subtypeVal_iff hKG] at hK
  obtain ⟨a, b, hl⟩ := G.exists_isLink he
  have : (G.carrier ↓∩ e) \ {⟨a, G.subset hl.left_mem⟩, ⟨b, G.subset hl.right_mem⟩} =
    G.carrier ↓∩ (G.edgeInterior e):= by grind [hl.interior_eq]
  have := hK.subset_of_isPrimitiveLink (hl.isPrimitiveLink.restrictSubtype (G.edge_subset he)) ?_ ?_
  · simpa [G.edge_subset he] using this
  · exact this ▸ interior_isOpen he
  rw [this, ← preimage_inter, Subtype.preimage_coe_nonempty]
  exact hne.mono <| by grind

theorem subset_closure_sdiff_vertexSet_of_isPreconnected (hK : IsPreconnected K)
    (hne : K.Nontrivial) (hc : IsCompact K) (hKG : K ⊆ G.carrier) : K ⊆ closure (K \ V(G)) := by
  let : T2Space K := (IsEmbedding.inclusion hKG).t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  let : Nontrivial K := nontrivial_coe_sort.mpr hne
  have hclosed : IsClosed (K ↓∩ V(G)) := G.isClosed.preimage (continuous_inclusion hKG)
  have htd : IsTotallyDisconnected (K ↓∩ V(G)) :=
    (IsEmbedding.inclusion hKG).isTotallyDisconnected fun C hC hconn ↦
      G.isTotallySeparated.isTotallyDisconnected C (hC.trans (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hx)) hconn
  have hdense := interior_eq_empty_iff_dense_compl.mp
    (htd.interior_eq_empty_of_isCompact hclosed.isCompact)
  refine fun x hx ↦ closure_mono ?_ <| closure_subtype.mp <| hdense ⟨x, hx⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2, hy⟩

theorem isCircuit_eq_inter_closure_edges (hK : IsCircuit K) (hc : IsCompact K)
    (hKG : K ⊆ G.carrier) : K = G.carrier ∩ closure (⋃₀ {e : Set X | e ∈ E(G) ∧ e ⊆ K}) := by
  have hclosed : IsClosed (G.carrier ↓∩ K) :=
    (IsInducing.subtypeVal.isCompact_preimage' hc (by simpa using hKG)).isClosed
  apply subset_antisymm
  · refine fun x hx ↦ ⟨hKG hx, closure_mono ?_ (G.subset_closure_sdiff_vertexSet_of_isPreconnected
      hK.isConnected.isPreconnected hK.nontrivial hc hKG hx)⟩
    intro y hy
    obtain ⟨e, he, hye⟩ := G.exists_edge_of_mem (hKG hy.left) hy.right
    exact mem_sUnion.mpr ⟨e, ⟨he, G.edge_subset_of_isCircuit hK hKG he ⟨y, hy.1, hye⟩⟩, hye.1⟩
  refine fun x ⟨hxG, hx⟩ ↦ hclosed.closure_subset (a := ⟨x, hxG⟩) ?_
  simp only [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.mpr hKG]
  exact closure_mono (sUnion_subset fun e (he : e ∈ E(G) ∧ e ⊆ K) ↦ he.2) hx

theorem subset_sUnion_edges_of_isPreconnected (hK : IsPreconnected K) (hne : K.Nontrivial)
    (hKG : K ⊆ G.carrier) (hF : F.Finite) (hFE : F ⊆ E(G)) (hcover : K \ V(G) ⊆ ⋃₀ F) :
    K ⊆ ⋃₀ F := by
  let A : Set G.carrier := Subtype.val ⁻¹' ⋃₀ F
  let V : Set G.carrier := Subtype.val ⁻¹' V(G)
  have hAG : ⋃₀ F ⊆ G.carrier := sUnion_subset fun e he ↦ G.edge_subset (hFE he)
  have hcA : IsCompact A := IsInducing.subtypeVal.isCompact_iff.mpr (by
    simpa only [A, Subtype.image_preimage_coe, inter_eq_right.mpr hAG] using
      hF.isCompact_sUnion (fun e he ↦ G.edge_isCompact (hFE he)))
  have hAV : (A ∩ V).Finite := by
    have heq : ⋃₀ F ∩ V(G) = ⋃ e ∈ F, G.edgeBoundary e := by
      ext x
      grind [mem_iUnion, edgeBoundary]
    exact heq ▸ hF.biUnion (fun e he ↦ G.edgeBoundary_finite (hFE he))
      |>.preimage Subtype.val_injective.injOn
  have hK' : IsPreconnected (G.carrier ↓∩ K) :=
    IsInducing.subtypeVal.isPreconnected_image.mp
      (by simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hKG] using hK)
  obtain ⟨y, hyK, hyV⟩ : ∃ y ∈ K, y ∉ V(G) := by
    by_contra! h
    have hs : (G.carrier ↓∩ K).Subsingleton :=
      G.isTotallySeparated.isTotallyDisconnected _ (fun x hx ↦ h x hx) hK'
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    exact hab (congrArg Subtype.val (hs (show (⟨a, hKG ha⟩ : G.carrier) ∈ _ from ha)
      (show (⟨b, hKG hb⟩ : G.carrier) ∈ _ from hb)))
  intro p hp
  by_contra hpA
  have hpV : p ∈ V(G) := by by_contra hpV; exact hpA (hcover ⟨hp, hpV⟩)
  obtain ⟨U, W, hU, hW, hpU, hAVW, hVW, hd⟩ :=
    G.isTotallySeparated.exists_separation_of_isCompact hAV.isCompact inter_subset_right
      (show (⟨p, hKG hp⟩ : G.carrier) ∈ V from hpV) (fun h ↦ hpA h.1)
  have hclosed : IsClosed (U ∩ V) := by
    have heq : U ∩ V = V \ W := by
      ext x
      constructor
      · exact fun h ↦ ⟨h.2, hd.notMem_of_mem_left h.1⟩
      · exact fun h ↦ ⟨(hVW h.1).resolve_right h.2, h.1⟩
    rw [heq]
    exact G.isClosed.sdiff hW
  have heq : (G.carrier ↓∩ K) ∩ (U \ A) = (G.carrier ↓∩ K) ∩ (U ∩ V) := by
    ext x
    exact ⟨fun ⟨hx, hxu, hxa⟩ ↦ ⟨hx, hxu, by_contra fun hxv ↦ hxa (hcover ⟨hx, hxv⟩)⟩,
      fun ⟨hx, hxu, hxv⟩ ↦ ⟨hx, hxu, fun hxa ↦ hd.notMem_of_mem_left hxu (hAVW ⟨hxa, hxv⟩)⟩⟩
  obtain ⟨z, hzK, hzO, hzN⟩ := hK' (U \ A) (U ∩ V)ᶜ (hU.sdiff hcA.isClosed) hclosed.isOpen_compl
    (by grind) ⟨⟨p, hKG hp⟩, hp, hpU, hpA⟩ ⟨⟨y, hKG hyK⟩, hyK, fun h ↦ hyV h.2⟩
  exact hzN ((heq ▸ (show z ∈ (G.carrier ↓∩ K) ∩ (U \ A) from ⟨hzK, hzO⟩)).2)

theorem isCircuit_eq_sUnion_edges_of_finite (hK : IsCircuit K) (hKG : K ⊆ G.carrier)
    (hF : {e | e ∈ E(G) ∧ e ⊆ K}.Finite) : K = ⋃₀ {e | e ∈ E(G) ∧ e ⊆ K} := by
  have hsub := G.subset_sUnion_edges_of_isPreconnected hK.isPreconnected hK.nontrivial hKG hF
    (fun _ he ↦ he.1) (fun p hp ↦ by
      obtain ⟨e, he, hpe⟩ := G.exists_edge_of_mem (hKG hp.left) hp.right
      exact mem_sUnion.mpr ⟨e, ⟨he, G.edge_subset_of_isCircuit hK hKG he ⟨p, hp.left, hpe⟩⟩,
      hpe.left⟩)
  exact hsub.antisymm (sUnion_subset fun _ he ↦ he.2)

theorem isCompact_of_isCircuit_of_finite_edges (hK : IsCircuit K) (hKG : K ⊆ G.carrier)
    (hF : {e | e ∈ E(G) ∧ e ⊆ K}.Finite) : IsCompact K := by
  rw [G.isCircuit_eq_sUnion_edges_of_finite hK hKG hF]
  exact hF.isCompact_sUnion (fun _ he ↦ G.edge_isCompact he.1)

def IsCircuitSet (G : GraphLike X) (C : Set (Set X)) : Prop :=
  ∃ K ⊆ G.carrier, IsCircuit K ∧ C = {e | e ∈ E(G) ∧ e ⊆ K}

lemma IsCircuitSet.subset (hC : G.IsCircuitSet C) : C ⊆ E(G) := by
  obtain ⟨K, hKG, hK, rfl⟩ := hC
  exact fun _ h ↦ h.1

end GraphLike
