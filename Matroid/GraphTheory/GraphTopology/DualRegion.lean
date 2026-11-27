module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Matroid.GraphTheory.GraphTopology.Dual
public import Matroid.GraphTheory.GraphTopology.ToGraph
public import Matroid.MiniTauCeti.JCT.Topology.JordanCurve

import Mathlib.Geometry.Manifold.Instances.Sphere
import Matroid.ForMathlib.Topology.RegularOpen
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Surface
import Matroid.MiniTauCeti.JCT.Topology.SphereJordan

@[expose] public section

open Set Topology Set.Notation
open scoped Graph

namespace GraphLike

variable {X : Type*} [TopologicalSpace X] {S T : GraphLike X} (D : Dual S T) {e g : Set X} {p : X}
  {C : Set (Set X)}

section Surface

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [Fact (Module.finrank ℝ H = 2)]
  [T2Space X] [ChartedSpace H X] {U : Set X} (hreg : interior (closure U) = U)
  (hfront : frontier U ⊆ T.carrier)

include H hreg hfront in
private theorem frontier_sides_of_mem_edgeInterior (hg : g ∈ E(T)) (hp : p ∈ T.edgeInterior g)
    (hU : p ∈ frontier U) : frontier U =ᶠ[𝓝 p] g ∧ PreconnectedSidesAt U p := by
  obtain ⟨a, -, b, -, hb, hl⟩ := T.exists_IsPrimitiveLink hg
  have hn : p ∉ T.edgeBoundary g := fun h ↦ hp.2 h.2
  refine hl.frontier_eventuallyEq_and_preconnectedSidesAt H ⟨hp.1, hb ▸ hn⟩ hreg hU ?_
  filter_upwards [T.carrier_eventuallyEq_edge hg hp] with q hq hqU
  exact hq.mp (hfront hqU)

include H hreg hfront in
theorem edge_subset_frontier_iff_of_regularOpen (hg : g ∈ E(T)) :
    g ⊆ frontier U ↔ (frontier U ∩ T.edgeInterior g).Nonempty := by
  refine T.edge_subset_iff_inter_edgeInterior_nonempty hg
    (isClosed_frontier.preimage continuous_subtypeVal) ?_
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hgerm := (frontier_sides_of_mem_edgeInterior H hreg hfront hg z.2 hz).1
  have h := continuous_subtypeVal.continuousAt.eventually hgerm
  exact Filter.mem_of_superset h (fun q hq ↦ hq.mpr q.2.1)

include H hreg hfront in
theorem coe_restrict_frontier_of_regularOpen : (T.restrict (frontier U) : Set X) = frontier U := by
  refine (T.restrict_subset _).antisymm fun p hp ↦ ?_
  by_cases hv : p ∈ V(T)
  · rw [coe_restrict]
    exact Or.inl ⟨hp, hv⟩
  obtain ⟨g, hg, hi⟩ := T.exists_edge_of_mem ⟨hfront hp, hv⟩
  have hsub := (edge_subset_frontier_iff_of_regularOpen H hreg hfront hg).2 ⟨p, hp, hi⟩
  exact edge_subset_restrict hg hsub hi.1

namespace Dual

include H in
theorem crosses_reverse (e : E(S)) : CrossesOnce e.val (D.edgeEquiv e).val := by
  obtain ⟨x, hx, y, hy, _, hL⟩ := S.exists_IsPrimitiveLink e.2
  obtain ⟨a, ha, b, hb, _, hM⟩ := T.exists_IsPrimitiveLink (D.edgeEquiv e).2
  have hs := D.source_vertices_disjoint.mono_right (T.edge_subset (D.edgeEquiv e).2)
  have ht := D.target_vertices_disjoint.mono_right (S.edge_subset e.2)
  exact (D.crosses e).symm_of_isPrimitiveLink H hL hM
    (hs.notMem_of_mem_left hx) (hs.notMem_of_mem_left hy)
    (ht.notMem_of_mem_left ha) (ht.notMem_of_mem_left hb)

omit [T2Space X] in include hfront in
private theorem mem_matched_edgeInterior_of_mem_frontier (e : E(S)) (hp : p ∈ e.val ∩ frontier U) :
    p ∈ T.edgeInterior (D.edgeEquiv e).val := by
  refine (D.inter_subset_inter_edgeInterior e _ ?_).2
  rw [← edge_inter_target_eq D e]
  exact ⟨hp.1, hfront hp.2⟩

include H hreg hfront in
theorem edgeEquiv_subset_frontier_iff (e : E(S)) :
    (D.edgeEquiv e).val ⊆ frontier U ↔ (e.val ∩ frontier U).Nonempty := by
  refine ⟨?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨p, hf, he⟩ := (D.crosses e).inter_nonempty
    exact fun h ↦ ⟨p, he, h hf⟩
  exact (edge_subset_frontier_iff_of_regularOpen H hreg hfront (D.edgeEquiv e).2).2
    ⟨p, hp.2, mem_matched_edgeInterior_of_mem_frontier D hfront e hp⟩

include D H hreg hfront in
theorem crossesOnce_frontier_iff (he : e ∈ E(S)) :
    CrossesOnce e (frontier U) ↔ (e ∩ frontier U).Nonempty :=
  ⟨CrossesOnce.inter_nonempty, fun hc ↦
    D.crossesOnce_of_matched_subset ⟨e, he⟩ (D.crosses_reverse H ⟨e, he⟩)
      ((D.edgeEquiv_subset_frontier_iff H hreg hfront ⟨e, he⟩).2 hc) hfront⟩

include H hreg hfront in
theorem mem_edgeCut_iff (e : E(S)) : e.val ∈ S.edgeCut U ↔ (D.edgeEquiv e).val ⊆ frontier U := by
  obtain ⟨x, hx, y, hy, hb, hl⟩ := S.exists_IsPrimitiveLink e.2
  rw [GraphLike.mem_edgeCut_iff (show S.IsLink e.val x y from ⟨e.2, hb⟩),
    edgeEquiv_subset_frontier_iff D H hreg hfront e]
  refine ⟨?_, fun h ↦ ?_⟩
  · contrapose!
    grind [hl.iff_mem_of_disjoint_frontier, disjoint_iff_inter_eq_empty]
  have hc := (D.crossesOnce_frontier_iff H hreg hfront e.2).2 h
  have hv := D.source_vertices_disjoint.mono_right hfront
  have diff := hc.not_iff_mem hl rfl (hv.notMem_of_mem_left hx) (hv.notMem_of_mem_left hy)
    fun p hp ↦ (frontier_sides_of_mem_edgeInterior H hreg hfront (D.edgeEquiv e).2
      (D.mem_matched_edgeInterior_of_mem_frontier hfront e hp) hp.2).2
  grind

include H in
theorem edgeEquiv_mem_edgeCut_iff {U : Set X} (hreg : interior (closure U) = U)
    (hS : frontier U ⊆ S.carrier) (e : E(S)) :
    (D.edgeEquiv e).val ∈ T.edgeCut U ↔ e.val ⊆ frontier U := by
  obtain ⟨x, hx, y, hy, hb, hl⟩ := T.exists_IsPrimitiveLink (D.edgeEquiv e).2
  have link : T.IsLink (D.edgeEquiv e).val x y := ⟨(D.edgeEquiv e).2, hb⟩
  rw [GraphLike.mem_edgeCut_iff link]
  constructor
  · intro h
    by_contra hn
    have hd : Disjoint (D.edgeEquiv e).val (frontier U) := by
      refine disjoint_left.mpr fun p hp hF ↦ hn ?_
      have hi := (D.carrier_inter_eq e).subset ⟨hS hF, hp⟩
      exact (edge_subset_frontier_iff_of_regularOpen H hreg hS e.2).2
        ⟨p, hF, (D.inter_subset_inter_edgeInterior e _ hi).1⟩
    have := hl.iff_mem_of_disjoint_frontier hd
    tauto
  · intro he
    have hc := D.crossesOnce_of_subset he hS
    have hv := D.target_vertices_disjoint.mono_right hS
    have diff := hc.not_iff_mem hl rfl (hv.notMem_of_mem_left hx) (hv.notMem_of_mem_left hy)
      fun p hp ↦ (frontier_sides_of_mem_edgeInterior H hreg hS e.2
        (D.inter_subset_inter_edgeInterior e _ ((D.carrier_inter_eq e).subset
          ⟨hS hp.2, hp.1⟩)).1 hp.2).2
    tauto

include H hfront in
theorem mem_edgeCut_iff_subset_frontier_interior_closure (e : E(S)) :
    e.val ∈ S.edgeCut U ↔ (D.edgeEquiv e).val ⊆ frontier (interior (closure U)) := by
  rw [edgeCut_eq_of_disjoint_frontier (D.source_vertices_disjoint.mono_right hfront)
    (interior_mono subset_closure) interior_subset]
  exact D.mem_edgeCut_iff H interior_closure_idem
    (frontier_interior_subset.trans (frontier_closure_subset.trans hfront)) e

include H hreg hfront

theorem edgeCut_eq_preimage_of_frontier_subset : S.edgeCut U = D.edgePreimage (𝒫 (frontier U)) := by
  rw [← inter_eq_right.mpr (S.edgeCut_subset U), ← Subtype.image_preimage_val]
  congr 1
  ext e
  exact mem_edgeCut_iff D H hreg hfront e

theorem isEdgeCut_preimage_of_frontier_subset : S.IsEdgeCut (D.edgePreimage (𝒫 (frontier U))) :=
  edgeCut_eq_preimage_of_frontier_subset D H hreg hfront ▸
    S.isEdgeCut_edgeCut_of_disjoint_frontier (D.source_vertices_disjoint.mono_right hfront)

end Dual

end Surface

namespace Dual

def faceRegion (U : Set X) : Set X :=
  interior (closure (⋃ v : V(T), ⋃ (_ : v.val ∈ U), (D.faceEquiv v).val))

theorem interior_closure_faceRegion (U : Set X) :
    interior (closure (D.faceRegion U)) = D.faceRegion U := interior_closure_idem

section Faces

variable [LocallyConnectedSpace X] (hS : IsClosed S.carrier) {U : Set X}

include hS

private theorem face_subset_region_or_exterior (v : V(T)) :
    (v.val ∈ U → (D.faceEquiv v).val ⊆ D.faceRegion U) ∧
    (v.val ∉ U → (D.faceEquiv v).val ⊆ interior (D.faceRegion U)ᶜ) := by
  let W := ⋃ w : V(T), ⋃ (_ : w.val ∈ U), (D.faceEquiv w).val
  have ho := isOpen_of_mem_faceSet (D.faceEquiv v).property hS
  refine ⟨fun hv ↦ ?_, fun hv ↦ interior_maximal (fun p hp hR ↦ ?_) ho⟩
  · exact interior_maximal (fun p hp ↦ subset_closure (mem_iUnion₂.mpr ⟨v, hv, hp⟩)) ho
  have hpW : p ∈ closure W := interior_subset hR
  obtain ⟨q, hqv, hqW⟩ := mem_closure_iff_nhds.mp hpW _ (ho.mem_nhds hp)
  obtain ⟨w, hw, hqw⟩ := mem_iUnion₂.mp hqW
  have heq : D.faceEquiv v = D.faceEquiv w :=
    Subtype.ext ((eq_connectedComponentIn_of_mem_faceSet (D.faceEquiv v).2 hqv).trans
    (eq_connectedComponentIn_of_mem_faceSet (D.faceEquiv w).2 hqw).symm)
  exact hv (D.faceEquiv.injective heq ▸ hw)

theorem mem_faceRegion_iff {x : X} (hv : x ∈ V(T)) : x ∈ D.faceRegion U ↔ x ∈ U := by
  have h := D.face_subset_region_or_exterior (U := U) hS ⟨x, hv⟩
  have hx := D.face_mem ⟨x, hv⟩
  exact ⟨fun hr ↦ by_contra fun hn ↦ interior_subset (h.2 hn hx) hr, fun hu ↦ h.1 hu hx⟩

theorem frontier_faceRegion_subset_carrier (U : Set X) : frontier (D.faceRegion U) ⊆ S.carrier := by
  intro p hp
  by_contra hn
  let F : F(S) := ⟨S.faceAt p, mem_faceSet_of_mem_faceAt hn⟩
  let v := D.faceEquiv.symm F
  have hF : p ∈ (D.faceEquiv v).val := by simpa [v, F] using (mem_faceAt hn)
  have h := D.face_subset_region_or_exterior (U := U) hS v
  by_cases hv : v.val ∈ U
  · exact (disjoint_frontier_iff_isOpen.mpr isOpen_interior).notMem_of_mem_left hp (h.1 hv hF)
  exact (interior_compl (s := D.faceRegion U) ▸ h.2 hv hF) (frontier_subset_closure hp)

end Faces

theorem edgePreimage_edgeCut_eq_restrict_frontier (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Fact (Module.finrank ℝ H = 2)] [T2Space X] [ChartedSpace H X]
    (hS : IsClosed S.carrier) (U : Set X) :
    D.edgePreimage (T.edgeCut U) = E(S.restrict (frontier (D.faceRegion U))) := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  rw [restrict_edgeSet, ← GraphLike.edgeCut_congr (fun _ hv ↦ D.mem_faceRegion_iff (U := U) hS hv)]
  ext e
  refine ⟨?_, fun ⟨he, hsub⟩ ↦ ?_⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨a.2, (D.edgeEquiv_mem_edgeCut_iff H (D.interior_closure_faceRegion U)
      (D.frontier_faceRegion_subset_carrier hS U) a).1 h⟩
  let a : E(S) := ⟨e, he⟩
  exact (D.mem_edgePreimage _ a).2 ((D.edgeEquiv_mem_edgeCut_iff H
    (D.interior_closure_faceRegion U) (D.frontier_faceRegion_subset_carrier hS U) a).2 hsub)

variable {J : Set X}

theorem edgePreimage_restrict_edgeSet (A : Set X) :
    D.edgePreimage E(T.restrict A) = D.edgePreimage (𝒫 A) := by
  rw [restrict_edgeSet]
  refine congrArg (Subtype.val '' ·) ?_
  ext e
  exact ⟨And.right, fun h ↦ ⟨(D.edgeEquiv e).2, h⟩⟩

theorem isEdgeCut_preimage_of_isCompact_isCircuit_sphere
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hJT : J ⊆ T.carrier) (hJ : IsCircuit J) (hc : IsCompact J) :
    S.IsEdgeCut (D.edgePreimage (𝒫 J)) := by
  obtain ⟨g⟩ := hX
  let : T2Space X := g.isEmbedding.t2Space
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X := g.symm.chartedSpace
  obtain ⟨U, V, hU, hV, -, -, hd, -, hf, hg⟩ := hJ.exists_sides_sphere hc ⟨g⟩
  have hreg := hU.interior_closure_eq_of_frontier_subset_closure hV hd
    ((hf.trans hg.symm).subset.trans frontier_subset_closure)
  simpa only [hf] using
    isEdgeCut_preimage_of_frontier_subset D (EuclideanSpace ℝ (Fin 2)) hreg (hf ▸ hJT)

section Plane

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fact (Module.finrank ℝ P = 2)]
  {S T : GraphLike P} (D : Dual S T) {J : Set P}

theorem edgeCut_inside_eq_preimage (hJT : J ⊆ T.carrier) (hJ : IsCircuit J) (hc : IsCompact J) :
    S.edgeCut (hJ.inside hc) = D.edgePreimage (𝒫 J) := by
  have hreg := (hJ.inside_isOpen hc).interior_closure_eq_of_frontier_subset_closure
    (hJ.outside_isOpen hc) (hJ.inside_disjoint_outside hc)
    (by rw [hJ.frontier_inside hc, hJ.closure_outside hc]; exact subset_union_right)
  simpa only [hJ.frontier_inside hc] using
    edgeCut_eq_preimage_of_frontier_subset D P hreg ((hJ.frontier_inside hc).symm ▸ hJT)

theorem isEdgeCut_preimage_of_isCompact_isCircuit_plane (hJT : J ⊆ T.carrier) (hJ : IsCircuit J)
    (hc : IsCompact J) : S.IsEdgeCut (D.edgePreimage (𝒫 J)) :=
  edgeCut_inside_eq_preimage D hJT hJ hc ▸ S.isEdgeCut_edgeCut_of_disjoint_frontier
    (D.source_vertices_disjoint.mono_right ((hJ.frontier_inside hc).symm ▸ hJT))

end Plane

private theorem isEdgeCut_preimage_cycle_of_circuit
    (h : ∀ {J}, J ⊆ T.carrier → IsCircuit J → IsCompact J → S.IsEdgeCut (D.edgePreimage (𝒫 J)))
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) := by
  obtain ⟨J, hJT, hJ, rfl⟩ := isCircuitSet_of_toGraph_isCycleSet hC
  rw [← T.restrict_edgeSet J, D.edgePreimage_restrict_edgeSet]
  exact h hJT hJ (T.isCompact_of_isCircuit_of_finite_edges hJ hJT hC.finite)

theorem isEdgeCut_preimage_of_isCycleSet_sphere
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) :=
  isEdgeCut_preimage_cycle_of_circuit D (isEdgeCut_preimage_of_isCompact_isCircuit_sphere D hX) hC

theorem isEdgeCut_preimage_of_isCycleSet_plane {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fact (Module.finrank ℝ P = 2)] {S T : GraphLike P} (D : Dual S T) {C : Set (Set P)}
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) :=
  isEdgeCut_preimage_cycle_of_circuit D (isEdgeCut_preimage_of_isCompact_isCircuit_plane D) hC

end Dual

end GraphLike
