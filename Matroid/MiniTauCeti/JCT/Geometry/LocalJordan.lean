module

public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Neighborhood
public import Matroid.MiniTauCeti.JCT.Topology.ArcInBall
public import Matroid.MiniTauCeti.JCT.Topology.JordanCurve
public import Matroid.MiniTauCeti.JCT.Geometry.PolygonalPath.Approximation

/-!
# Small Jordan circuits through an arc germ

An interior point of an arbitrary planar primitive link lies on arbitrarily small compact
circuits with the same carrier germ. The original link is not assumed polygonal.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Function Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {L : Set E} {x y p : E}

/-- Complete a local arc germ to a compact Jordan circuit in any prescribed neighborhood. -/
theorem IsPrimitiveLink.exists_small_circuit (hL : IsPrimitiveLink L x y)
    (hp : p ∈ L \ {x, y}) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ C, IsCircuit C ∧ IsCompact C ∧ C ⊆ N ∧ p ∈ C ∧ C =ᶠ[𝓝 p] L := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨B, a, b, hB, hab, hBL, hpB, hBgerm⟩ :=
    hL.exists_sublink_mem_nhds hp (ball_mem_nhds p hr)
  have hBball : B ⊆ ball p r := hBL.trans inter_subset_right
  have havoid : ({a, b}ᶜ : Set E) ∈ 𝓝 p :=
    (show IsClosed ({a, b} : Set E) from
      isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds hpB.2
  obtain ⟨A, u, v, hA, huv, hAB, hpA, -⟩ :=
    hB.exists_sublink_mem_nhds hpB havoid
  have hconn := hA.isPathConnected_ball_sdiff huv
    ((hAB.trans inter_subset_left).trans hBball)
  have haA : a ∉ A := fun h ↦ (hAB h).2 (by simp)
  have hbA : b ∉ A := fun h ↦ (hAB h).2 (by simp)
  obtain ⟨Q, hQ, hQsub⟩ :=
    (hconn.joinedIn a ⟨hBball hB.left_mem, haA⟩
      b ⟨hBball hB.right_mem, hbA⟩).exists_isSimple_polygonalPath_of_open
      (isOpen_ball.sdiff hA.isClosed)
  have hM : IsPrimitiveLink Q.toSet a b :=
    ⟨Q.toPath, .of_injective ((Q.injective_toPath_iff).mpr
      ⟨hQ, Q.length_pos_of_ne hab⟩), Q.toSet_eq_range_toPath.symm⟩
  have hpM : p ∉ Q.toSet := fun h ↦ (hQsub h).2 hpA.1
  obtain ⟨c, d, hcd, S, hSB, T, hTQ, hS, hT, hpS, -, hST⟩ :=
    hB.exists_sublinks_inter_eq_pair hM hM.isClosed hab hM.left_mem hM.right_mem
      ⟨hpB.1, hpM⟩
  have hgerm : S =ᶠ[𝓝 p] L :=
    (hS.local_agreement hB hpS hpB (Eventually.of_forall hSB)).trans hBgerm
  refine ⟨S ∪ T, hS.isCircuit_union hT hcd hST.subset,
    hS.isCompact.union hT.isCompact,
    union_subset (hSB.trans (hBball.trans hrN))
      (hTQ.trans ((hQsub.trans sdiff_subset).trans hrN)), Or.inl hpS.1, ?_⟩
  filter_upwards [hgerm, hT.isClosed.isOpen_compl.mem_nhds (fun h ↦ hpM (hTQ h))]
    with z hz hzT
  simpa only [mem_union, show z ∉ T from hzT, or_false] using hz
