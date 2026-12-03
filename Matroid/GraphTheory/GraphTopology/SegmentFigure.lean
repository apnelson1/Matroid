module

public import Matroid.GraphTheory.GraphTopology.Restriction
public import Matroid.GraphTheory.GraphTopology.Polygonal
public import Matroid.MiniTauCeti.JCT.Analysis.Convex.SegmentCutting

import Matroid.MiniTauCeti.JCT.Analysis.Convex.Segment
public import Matroid.MiniTauCeti.JCT.Topology.Order

@[expose] public section

open Set Function Set.Notation GraphLike unitInterval Topology Topology.IsInducing

section SegmentFigure

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] {G H : GraphLike X}
  {A C F e : Set X}

namespace GraphLike

theorem restrict_isPolygonal (hG : G.IsPolygonal) (A : Set X) : (G.restrict A).IsPolygonal := by
  intro e he
  rw [G.restrict_edgeSet A] at he
  exact hG he.1

theorem restrict_isStraightLine (hG : G.IsStraightLine) (A : Set X) :
    (G.restrict A).IsStraightLine := by
  rintro e x y ⟨he, h⟩
  rw [G.restrict_edgeSet A] at he
  rw [G.restrict_edgeBoundary he.2] at h
  exact hG ⟨he.1, h⟩

theorem isSegmentFigure_restrict (hG : G.IsStraightLine) (hV : (A ∩ V(G)).Finite)
    (hE : {e ∈ E(G) | e ⊆ A}.Finite) : IsSegmentFigure (G.restrict A : Set X) := by
  let : (G.restrict A).Finite := (G.restrict_finite_iff A).mpr ⟨hV, hE⟩
  exact (restrict_isStraightLine hG A).isSegmentFigure_carrier

theorem isSegmentFigure_relativeClosure_sdiff (hG : G.IsStraightLine) (C : Set X)
    (hV : (A ∩ V(G)).Finite) (hE : {e ∈ E(G) | e ⊆ A}.Finite) :
    IsSegmentFigure ((G : Set X) ∩ closure ((G.restrict A : Set X) \ G.restrict C)) := by
  rw [← G.coe_restrict_relativeClosure_sdiff C hV hE]
  let := G.restrict_relativeClosure_sdiff_finite C hV hE
  exact (restrict_isStraightLine hG _).isSegmentFigure_carrier

theorem isSegmentFigure_closure_sdiff [T2Space X] (hG : G.IsStraightLine) (C : Set X)
    (hV : (A ∩ V(G)).Finite) (hE : {e ∈ E(G) | e ⊆ A}.Finite) :
    IsSegmentFigure (closure ((G.restrict A : Set X) \ G.restrict C)) := by
  let : (G.restrict A).Finite := (G.restrict_finite_iff A).mpr ⟨hV, hE⟩
  have hsub : closure ((G.restrict A : Set X) \ G.restrict C) ⊆ (G : Set X) :=
    (closure_minimal sdiff_subset (G.restrict A).isCompact.isClosed).trans
      (G.restrict_subset_self A)
  simpa only [inter_eq_right.mpr hsub] using isSegmentFigure_relativeClosure_sdiff hG C hV hE

variable [ContinuousAdd X] [ContinuousSMul ℝ X] (S : Set X) (E : Set (X × X)) (F : Set X)
  [T2Space S] (hE : E.Finite) (hF : F.Finite) (hS : S = ⋃ e ∈ E, segment ℝ e.1 e.2) (hFS : F ⊆ S)

include hE hF hS hFS in
private theorem segment_decomposition :
    IsLinkDecomposition S (segmentPartitionVertices E F) (segmentPartitionPieces E F) := by
  refine IsLinkDecomposition.ofFinite (finite_segmentPartitionVertices hE hF)
    (finite_segmentPartitionPieces hE (hF.subset inter_subset_left)) ?_ ?_ ?_
  · rw [segmentPartition_union hE hF, ← hS, union_eq_right.mpr hFS]
  · intro d hd
    obtain ⟨a, -, b, -, hab, rfl, hv⟩ := segmentPartitionPieces_eq_segment hd
    exact ⟨a, b, isPrimitiveLink_segment hab, hv⟩
  · intro d hd f hf hdf
    exact disjoint_left.mpr fun x hx hy ↦
      hx.2 (segmentPartitionPieces_pairwise E F hd hf hdf ⟨hx.1, hy.1⟩)

noncomputable def ofSegments : GraphLike X :=
  (by exact segment_decomposition S E F hE hF hS hFS :
    IsLinkDecomposition S (segmentPartitionVertices E F) (segmentPartitionPieces E F)).toGraphLike

@[simp] theorem ofSegments_carrier : (ofSegments S E F hE hF hS hFS).carrier = S := rfl

@[simp] theorem ofSegments_vertexSet :
    V(ofSegments S E F hE hF hS hFS) = segmentPartitionVertices E F := rfl

@[simp] theorem ofSegments_edgeSet :
    E(ofSegments S E F hE hF hS hFS) = segmentPartitionPieces E F :=
  by exact (segment_decomposition S E F hE hF hS hFS).toGraphLike_edgeSet

instance ofSegments_finite : (ofSegments S E F hE hF hS hFS).Finite :=
  by
    exact (segment_decomposition S E F hE hF hS hFS).toGraphLike_finite
      (finite_segmentPartitionVertices hE hF)
      (finite_segmentPartitionPieces hE (hF.subset inter_subset_left))

theorem ofSegments_isStraightLine : (ofSegments S E F hE hF hS hFS).IsStraightLine := by
  rintro d x y ⟨hd, hb⟩
  rw [ofSegments_edgeSet] at hd
  obtain ⟨a, -, b, -, -, rfl, hv⟩ := segmentPartitionPieces_eq_segment hd
  change _ ∩ segmentPartitionVertices E F = {x, y} at hb
  rcases pair_eq_pair_iff.mp (hv.symm.trans hb) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  rw [hx, hy, segment_symm]

theorem ofSegments_cover {E' : Set (X × X)} (hE' : E' ⊆ E) :
    (⋃ e ∈ E', segment ℝ e.1 e.2) =
      ((⋃ e ∈ E', segment ℝ e.1 e.2) ∩ V(ofSegments S E F hE hF hS hFS)) ∪
        ⋃ d ∈ {d ∈ E(ofSegments S E F hE hF hS hFS) |
          d ⊆ ⋃ e ∈ E', segment ℝ e.1 e.2}, d := by
  simpa only [ofSegments_vertexSet, ofSegments_edgeSet] using
    segmentPartition_cover_biUnion hE hF hE'

end GraphLike

variable [ContinuousAdd X] [ContinuousSMul ℝ X] {A S F : Set X} {ι : Type*} [Finite ι]
  {S : ι → Set X} [T2Space ↥(⋃ i, S i)]

theorem IsSegmentFigure.exists_common_straightLineGraphLike
    (hS : ∀ i, IsSegmentFigure (S i))
    (hF : F.Finite) (hFS : F ⊆ ⋃ i, S i) :
    ∃ G : GraphLike X, G.Finite ∧ G.IsStraightLine ∧ G.carrier = ⋃ i, S i ∧
      F ⊆ G.vertexSet ∧
      ∀ i, S i = (S i ∩ G.vertexSet) ∪ ⋃ e ∈ {e ∈ E(G) | e ⊆ S i}, e := by
  classical
  choose E hE heq using hS
  have hUnion : (⋃ i, S i) = ⋃ e ∈ ⋃ i, E i, segment ℝ e.1 e.2 := by
    simp_rw [heq, biUnion_iUnion]
  let G := GraphLike.ofSegments (⋃ i, S i) (⋃ i, E i) F
    (finite_iUnion hE) hF hUnion hFS
  refine ⟨G, inferInstance, GraphLike.ofSegments_isStraightLine .., rfl,
    subset_segmentPartitionVertices _ _, fun i ↦ ?_⟩
  simpa only [← heq i] using
    GraphLike.ofSegments_cover (⋃ i, S i) (⋃ i, E i) F
      (finite_iUnion hE) hF hUnion hFS (subset_iUnion E i)

theorem IsSegmentFigure.exists_common_straightLineGraphLike_restrictions
    (hS : ∀ i, IsSegmentFigure (S i)) (hA : A.Finite) (hAS : A ⊆ ⋃ i, S i) :
    ∃ G : GraphLike X, G.Finite ∧ G.IsStraightLine ∧ G.carrier = ⋃ i, S i ∧
      A ⊆ G.vertexSet ∧ ∀ i, (G.restrict (S i) : Set X) = S i := by
  obtain ⟨G, hfin, hstraight, hcarrier, hvertices, hcover⟩ :=
    IsSegmentFigure.exists_common_straightLineGraphLike hS hA hAS
  refine ⟨G, hfin, hstraight, hcarrier, hvertices, fun i ↦ ?_⟩
  simpa only [GraphLike.coe_restrict, sUnion_eq_biUnion] using (hcover i).symm

theorem IsSegmentFigure.exists_straightLineGraphLike {S : Set X} [T2Space S]
    (hS : IsSegmentFigure S) (hF : F.Finite) (hFS : F ⊆ S) :
    ∃ G : GraphLike X, G.Finite ∧ G.IsStraightLine ∧ G.carrier = S ∧ F ⊆ G.vertexSet := by
  obtain ⟨E, hE, hcover⟩ := hS
  exact ⟨GraphLike.ofSegments S E F hE hF hcover hFS, inferInstance,
    GraphLike.ofSegments_isStraightLine .., rfl, subset_segmentPartitionVertices _ _⟩

theorem isSegmentFigure_iff_exists_straightLineGraphLike {S : Set X} [T2Space S] :
    IsSegmentFigure S ↔ ∃ G : GraphLike X, G.Finite ∧ G.IsStraightLine ∧ G.carrier = S := by
  constructor
  · intro hS
    obtain ⟨G, hfin, hstraight, hcarrier, _⟩ :=
      hS.exists_straightLineGraphLike finite_empty (empty_subset S)
    exact ⟨G, hfin, hstraight, hcarrier⟩
  rintro ⟨G, hfin, hstraight, rfl⟩
  let := hfin
  exact hstraight.isSegmentFigure_carrier

private theorem isSegmentFigure_image_segment_of_isCompact_ordConnected {T : Set I}
    (hc : IsCompact T) (ho : OrdConnected T) (a b : X) :
    IsSegmentFigure <| Path.segment a b '' T := by
  obtain rfl | hne := T.eq_empty_or_nonempty
  · simp
  obtain ⟨s, t, hst, rfl⟩ := IsEmbedding.id.exists_eq_image_Icc_of_isConnected_isCompact
    (by simp : T ⊆ range id) ⟨hne, ho.isPreconnected⟩ hc
  simp only [image_id, Path.segment_apply]
  rw [← image_image, image_subtypeVal_Icc, ← segment_eq_Icc (show (s : ℝ) ≤ t from hst),
    image_segment]
  exact isSegmentFigure_segment ..

theorem GraphLike.isSegmentFigure_of_isClosed_isPreconnected [G.Finite] (hG : G.IsStraightLine)
    (hCS : C ⊆ G.carrier) (hc : IsClosed (Subtype.val ⁻¹' C : Set G.carrier))
    (hconn : IsPreconnected C) : IsSegmentFigure C := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact isSegmentFigure_empty
  let : CompactSpace G.carrier := isCompact_iff_compactSpace.mp G.isCompact
  have hCc : IsCompact C := by
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hCS] using
      hc.isCompact.image continuous_subtypeVal
  have hCeq : C = (C ∩ V(G)) ∪ ⋃ e ∈ E(G), C ∩ e := by
    rw [← inter_iUnion₂, ← sUnion_eq_biUnion, ← inter_union_distrib_left,
      ← G.carrier_eq_vertexSet_union_sUnion_edges, inter_eq_left.mpr hCS]
  rw [hCeq]
  refine (IsSegmentFigure.of_finite <| Finite.vertexSet_finite.subset inter_subset_right).union
    (IsSegmentFigure.biUnion Finite.edgeSet_finite fun e he ↦ ?_)
  obtain ⟨a, _, b, _, hb, _⟩ := G.exists_IsPrimitiveLink he
  obtain rfl := hG ⟨he, hb⟩
  have hsegS : segment ℝ a b ⊆ G.carrier := G.edge_subset he
  let : T2Space ↥(segment ℝ a b) := (IsEmbedding.inclusion hsegS).t2Space
  by_cases hCe : C ⊆ segment ℝ a b
  · rw [inter_eq_left.mpr hCe]
    obtain ⟨x, y, he⟩ := hCc.exists_eq_segment_of_isConnected_of_subset_segment ⟨hne, hconn⟩ hCe
    rw [he]
    exact isSegmentFigure_segment x y
  have hab := hG.endpoints_ne he hb
  let f : I → G.carrier := fun t ↦
    ⟨Path.segment a b t, hsegS <| Path.range_segment a b ▸ mem_range_self t⟩
  have hf : Continuous f := (Path.segment a b).continuous.subtype_mk _
  have hrange : range f = Subtype.val ⁻¹' segment ℝ a b := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact Path.range_segment a b ▸ mem_range_self t
    intro hx
    obtain ⟨t, ht⟩ := (Path.range_segment a b).symm ▸ hx
    exact ⟨t, Subtype.ext ht⟩
  let K := G.carrier \ G.edgeInterior (segment ℝ a b)
  have hattach : range f ∩ Subtype.val ⁻¹' K ⊆ {f ⊥, f ⊤} := by
    intro x hx
    have hxseg : x.val ∈ segment ℝ a b := by
      have hxrange := hx.left
      rwa [hrange] at hxrange
    have hxends : x.val ∈ G.edgeBoundary (segment ℝ a b) :=
      G.edge_inter_remainder he ▸ ⟨hxseg, hx.right⟩
    rw [hb] at hxends
    change x = f (0 : I) ∨ x = f (1 : I)
    simpa only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
      f, Path.source, Path.target] using hxends
  have hcover : C ⊆ segment ℝ a b ∪ K := by rwa [union_sdiff_cancel' (G.edgeInterior_subset_edge _)]
  have hgap : (f ⁻¹' Subtype.val ⁻¹' C)ᶜ.OrdConnected := by
    refine hf.ordConnected_compl_preimage_of_isPreconnected
      (fun s t h ↦ Path.segment_injective_of_ne hab <| congrArg Subtype.val h)
      (G.edge_isClosed_remainder he) hattach ?_ (fun _ hx ↦ hrange ▸ hcover hx) ?_
    · rw [← subtypeVal.isPreconnected_image]
      simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hCS] using hconn
    rw [hrange]
    exact fun h ↦ hCe (fun x hx ↦ h (show (⟨x, hCS hx⟩ : G.carrier) ∈
      Subtype.val ⁻¹' C from hx))
  let L : LowerSet I := (upperClosure (f ⁻¹' Subtype.val ⁻¹' C)ᶜ).compl
  let R : UpperSet I := (lowerClosure (f ⁻¹' Subtype.val ⁻¹' C)ᶜ).compl
  have hLR : (L : Set I) ∪ R = f ⁻¹' Subtype.val ⁻¹' C := by
    simpa only [compl_compl] using hgap.compl_upperClosure_union_compl_lowerClosure
  have hcompact := (hc.preimage hf).isCompact
  have him : Path.segment a b '' (f ⁻¹' Subtype.val ⁻¹' C) = C ∩ segment ℝ a b := by
    change Path.segment a b '' Path.segment a b ⁻¹' C = _
    rw [image_preimage_eq_inter_range, Path.range_segment]
  simpa only [← image_union, hLR, him] using
    (isSegmentFigure_image_segment_of_isCompact_ordConnected (T := (L : Set I))
      hcompact.compl_upperClosure_compl L.lower.ordConnected a b).union <|
    isSegmentFigure_image_segment_of_isCompact_ordConnected (T := (R : Set I))
      hcompact.compl_lowerClosure_compl R.upper.ordConnected a b

end SegmentFigure

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fact (Module.finrank ℝ X = 2)] {G : GraphLike X} {e F : Set X} {p q : X}

theorem GraphLike.IsPolygonal.coe_restrict_frontier (hG : G.IsPolygonal) (hF : F ∈ F(G)) :
    (G.restrict (frontier F) : Set X) = frontier F ∩ G.carrier := by
  refine subset_antisymm (subset_inter (G.restrict_subset _) (G.restrict_subset_self _)) ?_
  rintro x ⟨hxF, hxG⟩
  by_cases hxV : x ∈ V(G)
  · rw [coe_restrict]
    exact Or.inl ⟨hxF, hxV⟩
  · obtain ⟨e, he, hxe⟩ := G.exists_edge_of_mem hxG hxV
    exact edge_subset_restrict he (edge_subset_frontier_of_mem he (hG he) hF hxe hxF) hxe.1

theorem GraphLike.IsPolygonal.coe_restrict_frontier_of_isClosed (hG : G.IsPolygonal) (hF : F ∈ F(G))
    (hc : IsClosed G.carrier) : (G.restrict (frontier F) : Set X) = frontier F := by
  rw [coe_restrict_frontier hG hF, inter_eq_left.mpr (frontier_subset_carrier_of_mem_faceSet hF hc)]

end
