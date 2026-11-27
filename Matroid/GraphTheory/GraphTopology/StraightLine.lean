module

public import Matroid.GraphTheory.GraphTopology.Polygonal

import Mathlib.Analysis.Convex.Topology
import Matroid.GraphTheory.GraphTopology.Basic
import Matroid.MiniTauCeti.JCT.Analysis.Convex.Segment

@[expose] public section

open Set Function Set.Notation

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] {G H : GraphLike X}
  {e f : Set X} {x y : X}

namespace GraphLike

def IsStraightLine (G : GraphLike X) : Prop :=
  ∀ ⦃e : Set X⦄, e ∈ E(G) → ∀ ⦃x y : X⦄, G.edgeBoundary e = {x, y} → e = segment ℝ x y

namespace IsStraightLine

theorem endpoints_ne (hG : G.IsStraightLine) (he : e ∈ E(G)) (h : G.edgeBoundary e = {x, y}) :
    x ≠ y := by
  intro hxy
  obtain ⟨z, hz⟩ := G.edgeInterior_nonempty he
  have hzS := G.edgeInterior_subset_edge e hz
  rw [hG he h, hxy, segment_same] at hzS
  have hzB : z ∈ G.edgeBoundary e := by simpa [h, hxy] using hzS
  exact hz.2 hzB.2

theorem interior_eq_openSegment (hG : G.IsStraightLine) (he : e ∈ E(G))
    (h : G.edgeBoundary e = {x, y}) : G.edgeInterior e = openSegment ℝ x y := by
  have hd : G.edgeInterior e = e \ G.edgeBoundary e := by
    simp only [edgeInterior, edgeBoundary]; ext z; simp
  rw [hd, h, hG he h, segment_sdiff_pair (hG.endpoints_ne he h)]

theorem edge_eq_of_boundary_eq (hG : G.IsStraightLine) (he : e ∈ E(G)) (hf : f ∈ E(G))
    (h : G.edgeBoundary e = G.edgeBoundary f) : e = f := by
  obtain ⟨x, _, y, _, hb, _⟩ := G.exists_IsPrimitiveLink he
  exact (hG he hb).trans (hG hf (h.symm.trans hb)).symm

theorem convex_range (hG : G.IsStraightLine) (he : e ∈ E(G)) : Convex ℝ e := by
  obtain ⟨x, _, y, _, h, _⟩ := G.exists_IsPrimitiveLink he
  rw [hG he h]
  exact convex_segment x y

theorem segment_inter_vertexSet (hG : G.IsStraightLine) (he : e ∈ E(G))
    (h : G.edgeBoundary e = {x, y}) : segment ℝ x y ∩ V(G) = {x, y} := by
  rwa [← hG he h]

theorem openSegment_disjoint_vertexSet (hG : G.IsStraightLine) (he : e ∈ E(G))
    (h : G.edgeBoundary e = {x, y}) : Disjoint (openSegment ℝ x y) V(G) := by
  rw [← hG.interior_eq_openSegment he h]
  exact disjoint_sdiff_left

theorem finite_iff (hG : G.IsStraightLine) : G.Finite ↔ V(G).Finite := by
  refine ⟨fun h ↦ h.vertexSet_finite, fun hV ↦ ⟨hV, ?_⟩⟩
  exact hV.finite_subsets.of_injOn (fun e he ↦ G.edgeBoundary_subset_vertexSet e)
    (fun e he f hf h ↦ hG.edge_eq_of_boundary_eq he hf h)

theorem isSegmentFigure_carrier (hG : G.IsStraightLine) [G.Finite] : IsSegmentFigure G.carrier := by
  rw [G.carrier_eq_vertexSet_union_sUnion_edges, sUnion_eq_biUnion]
  refine (IsSegmentFigure.of_finite Finite.vertexSet_finite).union
    (IsSegmentFigure.biUnion Finite.edgeSet_finite fun e he ↦ ?_)
  obtain ⟨x, _, y, _, h, _⟩ := G.exists_IsPrimitiveLink he
  rw [hG he h]
  exact isSegmentFigure_segment x y

theorem isPolygonal (hG : G.IsStraightLine) : G.IsPolygonal := by
  intro e he
  obtain ⟨x, _, y, _, hb, _⟩ := G.exists_IsPrimitiveLink he
  rw [hG he hb]
  exact isSegmentFigure_segment x y

section TopologicalVectorSpace

variable [ContinuousAdd X] [ContinuousSMul ℝ X]

theorem exists_edge_iff (hG : G.IsStraightLine) :
    (∃ e ∈ E(G), G.edgeBoundary e = {x, y}) ↔
      x ≠ y ∧ segment ℝ x y ⊆ G.carrier ∧ segment ℝ x y ∩ V(G) = {x, y} := by
  refine ⟨fun ⟨e, he, hb⟩ ↦ ⟨hG.endpoints_ne he hb, hG he hb ▸ G.edge_subset he,
    hG.segment_inter_vertexSet he hb⟩, fun ⟨hxy, hsub, hv⟩ ↦ ?_⟩
  have hopen : openSegment ℝ x y ⊆ G.carrier \ V(G) := by
    refine fun z hz ↦ ⟨hsub <| openSegment_subset_segment ℝ x y hz, fun hzV ↦ ?_⟩
    obtain rfl | rfl := hv.subset ⟨openSegment_subset_segment ℝ x y hz, hzV⟩
    · exact ne_of_mem_openSegment_left hxy hz rfl
    exact ne_of_mem_openSegment_right hxy hz rfl
  obtain ⟨e, he, _, hb⟩ :=
    G.exists_edge_of_isConnected_of_mem_closure ⟨⟨midpoint ℝ x y, midpoint_mem_openSegment x y⟩,
      (convex_openSegment x y).isPreconnected⟩ hopen hxy
      (hv.symm.subset (by simp)).right (hv.symm.subset (by simp)).right
      (segment_subset_closure_openSegment <| left_mem_segment ..) <|
      segment_subset_closure_openSegment <| right_mem_segment ..
  exact ⟨e, he, hb⟩

theorem of_finer (hG : G.IsStraightLine) (hGH : G.finer H) : H.IsStraightLine := by
  intro e he x y h
  obtain ⟨f, ⟨hf, -, hef⟩, -⟩ := finer.existsUnique_edge G hGH he
  obtain ⟨a, -, b, -, hab, -⟩ := G.exists_IsPrimitiveLink hf
  have hseg : segment ℝ a b ⊆ G.carrier := hG hf hab ▸ G.edge_subset hf
  let : T2Space ↥(segment ℝ a b) := (Topology.IsEmbedding.inclusion hseg).t2Space
  refine (H.edge_isPrimitiveLink he h).eq_segment_of_subset (a := a) (b := b) ?_
  rw [← hG hf hab]
  exact hef

end TopologicalVectorSpace

end GraphLike.IsStraightLine
