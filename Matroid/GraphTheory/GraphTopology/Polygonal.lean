module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Matroid.GraphTheory.GraphTopology.Defs
public import Matroid.MiniTauCeti.JCT.Geometry.SegmentFigure.Basic

import Matroid.GraphTheory.GraphTopology.Basic
import Matroid.MiniTauCeti.JCT.Analysis.Convex.Segment
import Matroid.MiniTauCeti.JCT.Geometry.PrimitiveLink
import Matroid.MiniTauCeti.JCT.Geometry.SegmentFigure.Accessibility
import Matroid.MiniTauCeti.JCT.Geometry.StarComponents

@[expose] public section

open Function Set Topology Metric

namespace GraphLike

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] {G H : GraphLike X}
  {x y : X} {e f : Set X}

def IsStraightLine (G : GraphLike X) : Prop :=
  ∀ ⦃e : Set X⦄ ⦃x y⦄, G.IsLink e x y → e = segment ℝ x y

namespace IsStraightLine

theorem endpoints_ne (hG : G.IsStraightLine) (he : e ∈ E(G)) (h : G.edgeBoundary e = {x, y}) :
    x ≠ y := by
  intro hxy
  obtain ⟨z, hz⟩ := G.edgeInterior_nonempty he
  have hzS := G.edgeInterior_subset_edge e hz
  rw [hG ⟨he, h⟩, hxy, segment_same] at hzS
  have hzB : z ∈ G.edgeBoundary e := by simpa [h, hxy] using hzS
  exact hz.2 hzB.2

theorem interior_eq_openSegment (hG : G.IsStraightLine) (he : e ∈ E(G))
    (h : G.edgeBoundary e = {x, y}) : G.edgeInterior e = openSegment ℝ x y := by
  have hd : G.edgeInterior e = e \ G.edgeBoundary e := by
    simp only [edgeInterior, edgeBoundary]; ext z; simp
  rw [hd, h, hG ⟨he, h⟩, segment_sdiff_pair (hG.endpoints_ne he h)]

theorem edge_eq_of_boundary_eq (hG : G.IsStraightLine) (he : e ∈ E(G)) (hf : f ∈ E(G))
    (h : G.edgeBoundary e = G.edgeBoundary f) : e = f := by
  obtain ⟨x, -, y, -, hb, -⟩ := G.exists_IsPrimitiveLink he
  exact (hG ⟨he, hb⟩).trans (hG ⟨hf, (h.symm.trans hb)⟩).symm

theorem convex_range (hG : G.IsStraightLine) (he : e ∈ E(G)) : Convex ℝ e := by
  obtain ⟨x, -, y, -, h, -⟩ := G.exists_IsPrimitiveLink he
  rw [hG ⟨he, h⟩]
  exact convex_segment x y

theorem segment_inter_vertexSet (hG : G.IsStraightLine) (he : e ∈ E(G))
    (h : G.edgeBoundary e = {x, y}) : segment ℝ x y ∩ V(G) = {x, y} := by
  rwa [← hG ⟨he, h⟩]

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
  obtain ⟨x, -, y, -, h, -⟩ := G.exists_IsPrimitiveLink he
  rw [hG ⟨he, h⟩]
  exact isSegmentFigure_segment x y

section TopologicalVectorSpace

variable [ContinuousAdd X] [ContinuousSMul ℝ X]

theorem exists_edge_iff (hG : G.IsStraightLine) :
    (∃ e ∈ E(G), G.edgeBoundary e = {x, y}) ↔
      x ≠ y ∧ segment ℝ x y ⊆ G.carrier ∧ segment ℝ x y ∩ V(G) = {x, y} := by
  refine ⟨fun ⟨e, he, hb⟩ ↦ ⟨hG.endpoints_ne he hb, hG ⟨he, hb⟩ ▸ G.edge_subset he,
    hG.segment_inter_vertexSet he hb⟩, fun ⟨hxy, hsub, hv⟩ ↦ ?_⟩
  have hopen : openSegment ℝ x y ⊆ G.carrier \ V(G) := by
    refine fun z hz ↦ ⟨hsub <| openSegment_subset_segment ℝ x y hz, fun hzV ↦ ?_⟩
    obtain rfl | rfl := hv.subset ⟨openSegment_subset_segment ℝ x y hz, hzV⟩
    · exact ne_of_mem_openSegment_left hxy hz rfl
    exact ne_of_mem_openSegment_right hxy hz rfl
  obtain ⟨e, he, -, hb⟩ :=
    G.exists_edge_of_isConnected_of_mem_closure ⟨⟨midpoint ℝ x y, midpoint_mem_openSegment x y⟩,
      (convex_openSegment x y).isPreconnected⟩ hopen hxy
      (hv.symm.subset (by simp)).right (hv.symm.subset (by simp)).right
      (segment_subset_closure_openSegment <| left_mem_segment ..) <|
      segment_subset_closure_openSegment <| right_mem_segment ..
  exact ⟨e, he, hb⟩

theorem of_finer (hG : G.IsStraightLine) (hGH : G.finer H) : H.IsStraightLine := by
  intro e x y h
  obtain ⟨f, ⟨hf, -, hef⟩, -⟩ := hGH.existsUnique_edge h.1
  obtain ⟨a, -, b, -, hab, -⟩ := G.exists_IsPrimitiveLink hf
  have hseg : segment ℝ a b ⊆ G.carrier := hG ⟨hf, hab⟩ ▸ G.edge_subset hf
  let : T2Space ↥(segment ℝ a b) := (Topology.IsEmbedding.inclusion hseg).t2Space
  refine (IsLink.isPrimitiveLink h).eq_segment_of_subset (a := a) (b := b) ?_
  rw [← hG ⟨hf, hab⟩]
  exact hef

end TopologicalVectorSpace
end IsStraightLine

def IsPolygonal (G : GraphLike X) : Prop :=
  ∀ {e : Set X}, e ∈ E(G) → IsSegmentFigure e

theorem IsPolygonal.isSegmentFigure_carrier (hG : G.IsPolygonal) [G.Finite] :
    IsSegmentFigure G.carrier := by
  rw [G.carrier_eq_vertexSet_union_sUnion_edges, sUnion_eq_biUnion]
  exact (IsSegmentFigure.of_finite Finite.vertexSet_finite).union
    (IsSegmentFigure.biUnion Finite.edgeSet_finite fun _ he ↦ hG he)

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : GraphLike X} {F : Set X}

theorem exists_segment_sdiff_subset_of_mem_frontier (hpoly : IsSegmentFigure G.carrier)
    {p : X} (hp : p ∈ G.carrier) (hF : F ∈ F(G)) (hpF : p ∈ frontier F) :
    ∃ y : X, y ≠ p ∧ segment ℝ p y \ {p} ⊆ F := by
  obtain ⟨w, hw⟩ := nonempty_of_mem_faceSet hF
  rw [eq_connectedComponentIn_of_mem_faceSet hF hw] at hpF ⊢
  exact hpoly.exists_segment_sdiff_subset_connectedComponentIn_compl hp hpF

theorem exists_radius_edgeInterior (G : GraphLike X) {e : Set X} (he : e ∈ E(G))
    (hpoly : IsSegmentFigure e) {p : X} (hp : p ∈ G.edgeInterior e) :
    ∃ ρ > 0, ∃ Y : Finset X, ↑Y ⊆ sphere p ρ ∧ Y.card = 2 ∧ ↑Y ⊆ e ∧
      closedBall p ρ ∩ G.carrier = {p} ∪ ⋃ y ∈ Y, segment ℝ p y := by
  obtain ⟨a, _, b, _, hb, hlink⟩ := G.exists_IsPrimitiveLink he
  have hends : p ∉ ({a, b} : Set X) := fun h ↦ hp.2 (hb.symm ▸ h).2
  obtain ⟨δ, hδ, hlocal⟩ := Metric.mem_nhds_iff.mp (G.carrier_eventuallyEq_edge he hp)
  obtain ⟨ρ, hρ, hρδ, Y, hcard, hY, hstar⟩ :=
    hlink.exists_local_star_two_le hpoly hp.1 (Or.inr hends) (half_pos hδ)
  have heq : closedBall p ρ ∩ G.carrier = closedBall p ρ ∩ e := by
    ext x
    by_cases hx : x ∈ closedBall p ρ
    · have hxδ : x ∈ ball p δ :=
        mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (hρδ.trans_lt (half_lt_self hδ)))
      simp only [mem_inter_iff, hx, true_and]
      exact hlocal hxδ
    · simp [hx]
  refine ⟨ρ, hρ, Y, hY, hcard, ?_, heq.trans hstar⟩
  intro y hy
  have hyS : y ∈ {p} ∪ ⋃ y ∈ Y, segment ℝ p y :=
    Or.inr (mem_iUnion₂.mpr ⟨y, hy, right_mem_segment ℝ p y⟩)
  exact (hstar.symm ▸ hyS).2

end Normed

section Plane

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fact (Module.finrank ℝ X = 2)] {G : GraphLike X} {e F : Set X} {p q : X}

theorem edge_subset_frontier_of_mem (he : e ∈ E(G)) (hpoly : IsSegmentFigure e)
    (hF : F ∈ F(G)) (hp : p ∈ G.edgeInterior e) (hpF : p ∈ frontier F) :
    e ⊆ frontier F := by
  obtain ⟨w, hw⟩ := nonempty_of_mem_faceSet hF
  have hFeq := eq_connectedComponentIn_of_mem_faceSet hF hw
  let U : Set (G.edgeInterior e) := Subtype.val ⁻¹' frontier F
  have hUopen : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    change z.1 ∈ frontier F at hz
    obtain ⟨r, hr, Y, hY, hcard, _, hstar⟩ := G.exists_radius_edgeInterior he hpoly z.2
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨C, hC, hCF⟩ := exists_sector_subset_connectedComponentIn_compl
      hYne hstar (mem_ball_self hr) (hFeq ▸ hz)
    have hCF' : C ⊆ F := hFeq ▸ hCF
    refine ⟨Subtype.val ⁻¹' ball z.1 r, ?_,
      isOpen_ball.preimage continuous_subtypeVal, mem_ball_self hr⟩
    intro q hq
    have hqG : q.1 ∈ G.carrier := G.edge_subset he q.2.1
    refine ⟨closure_mono hCF'
      (ball_inter_subset_closure_sector_of_card_eq_two hr hY hcard hstar hC ⟨hq, hqG⟩), ?_⟩
    exact fun h ↦ subset_compl_of_mem_faceSet hF (interior_subset h) hqG
  exact (G.edge_subset_iff_inter_edgeInterior_nonempty he
    (isClosed_frontier.preimage continuous_subtypeVal) hUopen).mpr ⟨p, hpF, hp⟩

theorem isBoundaryEdge_iff (he : e ∈ E(G)) (hpoly : IsSegmentFigure e) :
    G.IsBoundaryEdge e F ↔ F ∈ F(G) ∧ e ⊆ frontier F := by
  constructor
  · rintro ⟨hF, _, p, hp, hpF⟩
    exact ⟨hF, edge_subset_frontier_of_mem he hpoly hF hp hpF⟩
  · rintro ⟨hF, hsub⟩
    obtain ⟨p, hp⟩ := G.edgeInterior_nonempty he
    exact ⟨hF, he, p, hp, hsub hp.1⟩

theorem boundingFaces_eq (he : e ∈ E(G)) (hpoly : IsSegmentFigure e)
    (hp : p ∈ G.edgeInterior e) (hq : q ∈ G.edgeInterior e) :
    G.boundingFaces p = G.boundingFaces q := by
  ext F
  exact ⟨fun ⟨hF, hpF⟩ ↦ ⟨hF, edge_subset_frontier_of_mem he hpoly hF hp hpF hq.1⟩,
    fun ⟨hF, hqF⟩ ↦ ⟨hF, edge_subset_frontier_of_mem he hpoly hF hq hqF hp.1⟩⟩

omit [Fact (Module.finrank ℝ X = 2)] in
private lemma sector_subset_compl_carrier {r : ℝ} {Y : Finset X} {C : Set X} (hYne : Y.Nonempty)
    (hstar : closedBall p r ∩ G.carrier = {p} ∪ ⋃ y ∈ Y, segment ℝ p y)
    (hC : C ∈ sectors p r Y) : C ⊆ G.carrierᶜ := by
  intro z hz hzG
  have hzD := subset_diskMinusRadii_of_mem_sectors hC hz
  have hzstar := hstar ▸ (show z ∈ closedBall p r ∩ G.carrier from
    ⟨ball_subset_closedBall hzD.1, hzG⟩)
  apply hzD.2
  rcases hzstar with rfl | hrad
  · obtain ⟨y, hy⟩ := hYne
    exact mem_iUnion₂.mpr ⟨y, hy, left_mem_segment ℝ _ y⟩
  · exact hrad

theorem boundingFaces_nonempty (he : e ∈ E(G)) (hpoly : IsSegmentFigure e)
    (hp : p ∈ G.edgeInterior e) : (G.boundingFaces p).Nonempty := by
  obtain ⟨r, hr, Y, hY, hcard, _, hstar⟩ := G.exists_radius_edgeInterior he hpoly hp
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hn : (sectors p r Y).ncard = 2 := by rw [ncard_sectors hr hYne hY, hcard]
  obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (sectors p r Y).ncard ≠ 0)
  have hconn := isConnected_of_mem_sectors hC
  have hCS := sector_subset_compl_carrier hYne hstar hC
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hCF : C ⊆ G.faceAt x := hconn.isPreconnected.subset_connectedComponentIn hx hCS
  have hF : G.faceAt x ∈ F(G) := mem_faceSet_of_mem_faceAt (hCS hx)
  refine ⟨G.faceAt x, hF, closure_mono hCF (mem_closure_of_mem_sectors hr hYne hY hC), ?_⟩
  exact fun h ↦ subset_compl_of_mem_faceSet hF (interior_subset h) (G.edge_subset he hp.1)

theorem encard_boundingFaces_le_two (he : e ∈ E(G)) (hpoly : IsSegmentFigure e)
    (hp : p ∈ G.edgeInterior e) : (G.boundingFaces p).encard ≤ 2 := by
  classical
  obtain ⟨r, hr, Y, hY, hcard, _, hstar⟩ := G.exists_radius_edgeInterior he hpoly hp
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hn : (sectors p r Y).ncard = 2 := by rw [ncard_sectors hr hYne hY, hcard]
  have hfin : (sectors p r Y).Finite := finite_of_ncard_ne_zero (by omega)
  let g : Set X → Set X := fun C ↦ G.faceAt (if h : C.Nonempty then h.some else p)
  have hsub : G.boundingFaces p ⊆ g '' sectors p r Y := by
    rintro F ⟨hF, hpF⟩
    obtain ⟨w, hw⟩ := nonempty_of_mem_faceSet hF
    have hFeq := eq_connectedComponentIn_of_mem_faceSet hF hw
    obtain ⟨C, hC, hCF⟩ := exists_sector_subset_connectedComponentIn_compl
      hYne hstar (mem_ball_self hr) (hFeq ▸ hpF)
    have hCne := (isConnected_of_mem_sectors hC).nonempty
    refine ⟨C, hC, ?_⟩
    simp only [g, dite_eq_left hCne]
    exact (eq_connectedComponentIn_of_mem_faceSet hF (hFeq ▸ hCF hCne.some_mem)).symm
  calc (G.boundingFaces p).encard ≤ (g '' sectors p r Y).encard := encard_le_encard hsub
    _ ≤ (sectors p r Y).encard := encard_image_le _ _
    _ = 2 := by rw [← hfin.cast_ncard_eq, hn]; rfl

theorem ncard_boundingFaces_le_two (he : e ∈ E(G)) (hpoly : IsSegmentFigure e)
    (hp : p ∈ G.edgeInterior e) : (G.boundingFaces p).ncard ≤ 2 :=
  (encard_le_coe_iff_finite_ncard_le.mp (encard_boundingFaces_le_two he hpoly hp)).2

theorem exists_mem_faceSet_edge_subset_frontier (he : e ∈ E(G)) (hpoly : IsSegmentFigure e) :
    ∃ F ∈ F(G), e ⊆ frontier F := by
  obtain ⟨p, hp⟩ := G.edgeInterior_nonempty he
  obtain ⟨F, hF, hpF⟩ := boundingFaces_nonempty he hpoly hp
  exact ⟨F, hF, edge_subset_frontier_of_mem he hpoly hF hp hpF⟩

end Plane

end GraphLike
