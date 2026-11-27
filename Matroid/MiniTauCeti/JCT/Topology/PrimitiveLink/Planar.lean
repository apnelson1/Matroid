module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Matroid.MiniTauCeti.JCT.Topology.Crossing
public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Matroid.MiniTauCeti.JCT.Geometry.LocalJordan
import Matroid.MiniTauCeti.JCT.Topology.JordanLocalSides

/-!
# Local sides and crossing symmetry of planar primitive links

Arbitrary primitive links, including loops, have two connected local sides at each interior
point. At an isolated interior contact, a boundary crossing is symmetric in the two links.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Function Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {S T L U : Set E} {a b x y p : E}

/-- An interior point of a planar primitive link has arbitrarily small open neighborhoods
partitioned into two connected open sides, both incident at every link point in the neighborhood. -/
theorem IsPrimitiveLink.exists_local_partition_frontier (hL : IsPrimitiveLink L x y)
    (hp : p ∈ L \ {x, y}) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ W U V : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ W \ L = U ∪ V ∧ W ∩ L ⊆ frontier U ∩ frontier V := by
  obtain ⟨C, hC, hc, -, hpC, hgerm⟩ := hL.exists_small_circuit hp hN
  have hN' : N ∩ {z | (z ∈ C) ↔ (z ∈ L)} ∈ 𝓝 p := inter_mem hN hgerm
  obtain ⟨W, U, V, hWo, hpW, hWN, hUo, hVo, hU, hV, hdis, hcover, hpfr⟩ :=
    hC.exists_local_partition hc hpC hN'
  have hfr : W ∩ C ⊆ frontier U ∩ frontier V := by
    have hi : W ∩ C ⊆ frontier (W ∩ hC.inside hc) := by
      intro z hz
      rw [inter_comm W, ← hC.frontier_inside hc] at hz
      simpa only [inter_comm W] using ((frontier_inter_open_inter hWo).symm ▸ hz).1
    have ho : W ∩ C ⊆ frontier (W ∩ hC.outside hc) := by
      intro z hz
      rw [inter_comm W, ← hC.frontier_outside hc] at hz
      simpa only [inter_comm W] using ((frontier_inter_open_inter hWo).symm ▸ hz).1
    rcases hC.inter_sides_eq_of_local_partition hc hpC (hWo.mem_nhds hpW)
      hU.isPreconnected hV.isPreconnected hcover with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact fun z hz ↦ ⟨hu ▸ hi hz, hv ▸ ho hz⟩
    · exact fun z hz ↦ ⟨hu ▸ ho hz, hv ▸ hi hz⟩
  refine ⟨W, U, V, hWo, hpW, hWN.trans inter_subset_left,
    hUo, hVo, hU, hV, hdis, ?_, fun z hz ↦ hfr ⟨hz.1, Iff.mpr (hWN hz.1).2 hz.2⟩⟩
  rw [← hcover]
  ext z
  constructor <;> rintro ⟨hzW, hz⟩ <;> refine ⟨hzW, ?_⟩
  · exact fun hzC ↦ hz (Iff.mp (hWN hzW).2 hzC)
  · exact fun hzL ↦ hz (Iff.mpr (hWN hzW).2 hzL)

private theorem exists_component_germ_of_not_crossing {J : Set E}
    (hJ : IsCircuit J) (hc : IsCompact J) (hpS : p ∈ S)
    (hiso : S ∩ J =ᶠ[𝓝 p] {p}) (hn : p ∉ boundaryCrossings S (hJ.inside hc)) :
    ∃ q ∉ J, ∀ᶠ z in 𝓝 p, z ∈ S \ {p} → z ∈ connectedComponentIn Jᶜ q := by
  have hnot : ¬ (p ∈ closure (S ∩ hJ.inside hc) ∧
      p ∈ closure (S ∩ hJ.outside hc)) := by
    intro h
    apply hn
    rw [mem_boundaryCrossings_iff, (hJ.inside_isOpen hc).interior_eq,
      hJ.interior_compl_inside hc]
    exact ⟨hpS, h⟩
  have hside : ∀ᶠ z in 𝓝 p, z ∈ S \ {p} →
      z ∈ hJ.inside hc ∨ z ∈ hJ.outside hc := by
    filter_upwards [hiso] with z hz hzS
    apply hJ.mem_inside_or_mem_outside hc
    exact fun hzJ ↦ hzS.2 (Iff.mp hz ⟨hzS.1, hzJ⟩)
  rcases not_and_or.mp hnot with hi | ho
  · obtain ⟨q, hq⟩ := hJ.outside_nonempty hc
    refine ⟨q, hJ.outside_subset_compl hc hq, ?_⟩
    filter_upwards [hside, isClosed_closure.isOpen_compl.mem_nhds hi] with z hz hzcl hzS
    rw [← hJ.outside_eq_connectedComponentIn hc hq]
    exact (hz hzS).resolve_left (fun h ↦ hzcl (subset_closure ⟨hzS.1, h⟩))
  · obtain ⟨q, hq⟩ := hJ.inside_nonempty hc
    refine ⟨q, hJ.inside_subset_compl hc hq, ?_⟩
    filter_upwards [hside, isClosed_closure.isOpen_compl.mem_nhds ho] with z hz hzcl hzS
    rw [← hJ.inside_eq_connectedComponentIn hc hq]
    exact (hz hzS).resolve_right (fun h ↦ hzcl (subset_closure ⟨hzS.1, h⟩))

/-- Boundary crossing at an isolated contact in the interiors of two planar primitive links
is symmetric. Only the germs of the intersection and of the witnessing frontier are prescribed. -/
theorem IsPrimitiveLink.exists_reverse_boundaryCrossing
    (hS : IsPrimitiveLink S a b) (hT : IsPrimitiveLink T x y)
    (hpS : p ∈ S \ {a, b}) (hpT : p ∈ T \ {x, y})
    (hiso : S ∩ T =ᶠ[𝓝 p] {p}) (hfront : frontier U =ᶠ[𝓝 p] S)
    (hcross : p ∈ boundaryCrossings T U) :
    ∃ V, frontier V =ᶠ[𝓝 p] T ∧ p ∈ boundaryCrossings S V := by
  obtain ⟨J, hJ, hc, -, hpJ, hJT⟩ := hT.exists_small_circuit hpT (N := univ) (by simp)
  refine ⟨hJ.inside hc, by rwa [hJ.frontier_inside hc], ?_⟩
  by_contra hn
  have hSJ : S ∩ J =ᶠ[𝓝 p] {p} :=
    (EventuallyEqSet.inter (EventuallyEqSet.rfl (s := S)) hJT).trans hiso
  obtain ⟨q, hq, hside⟩ := exists_component_germ_of_not_crossing hJ hc hpS.1 hSJ hn
  obtain ⟨r, hr, hrxy⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds hpT.2)
  have hN : ball p (r / 2) ∩ {z | (z ∈ J) ↔ (z ∈ T)} ∈ 𝓝 p :=
    inter_mem (ball_mem_nhds p (half_pos hr)) hJT
  obtain ⟨O, hOo, hOconn, hOsub, hOn⟩ :=
    hJ.exists_connected_nhdsWithin_compl hc hpJ hq hN
  have hOT : O ⊆ Tᶜ := by
    intro z hz hzT
    exact connectedComponentIn_subset Jᶜ q (hOsub hz).1
      (Iff.mpr (hOsub hz).2.2 hzT)
  have hpO : p ∉ O := fun hz ↦ hOT hz hpT.1
  obtain ⟨G, hG, hGO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hOn
  have hsmall : ball p (r / 2) ∩ (G ∩ {z | z ∈ S \ {p} →
      z ∈ connectedComponentIn Jᶜ q}) ∩ {z | (z ∈ S ∩ T) ↔ (z ∈ ({p} : Set E))}
      ∈ 𝓝 p := inter_mem (inter_mem (ball_mem_nhds p (half_pos hr))
        (inter_mem hG hside)) hiso
  obtain ⟨A, u, v, hA, huv, hAsub, hpA, hAS⟩ := hS.exists_sublink_mem_nhds hpS hsmall
  have hAO : A \ {p} ⊆ O := by
    intro z hz
    exact hGO ⟨(hAsub hz.1).2.1.2.1,
      (hAsub hz.1).2.1.2.2 ⟨(hAsub hz.1).1, hz.2⟩⟩
  have huO : u ∈ O := hAO ⟨hA.left_mem, by
    rintro rfl
    exact hpA.2 (by simp)⟩
  have hvO : v ∈ O := hAO ⟨hA.right_mem, by
    rintro rfl
    exact hpA.2 (by simp)⟩
  obtain ⟨Q, hQ, hQO⟩ :=
    ((hOo.isConnected_iff_isPathConnected.mp hOconn).joinedIn
      u huO v hvO).exists_isSimple_polygonalPath_of_open hOo
  have hM : IsPrimitiveLink Q.toSet u v :=
    ⟨Q.toPath, .of_injective ((Q.injective_toPath_iff).mpr
      ⟨hQ, Q.length_pos_of_ne huv⟩), Q.toSet_eq_range_toPath.symm⟩
  have hpM : p ∉ Q.toSet := fun hz ↦ hpO (hQO hz)
  obtain ⟨c, d, hcd, B, hBA, D, hDM, hB, hD, hpB, -, hBD⟩ :=
    hA.exists_sublinks_inter_eq_pair hM hM.isClosed huv hM.left_mem hM.right_mem
      ⟨hpA.1, hpM⟩
  let C := B ∪ D
  have hC : IsCircuit C := hB.isCircuit_union hD hcd hBD.subset
  have hCc : IsCompact C := hB.isCompact.union hD.isCompact
  have hCB : C ⊆ ball p (r / 2) := union_subset
    (fun z hz ↦ (hAsub (hBA hz)).2.1.1) (fun z hz ↦ (hOsub (hQO (hDM hz))).2.1)
  have hCS : C =ᶠ[𝓝 p] S := by
    have hBS := (hB.local_agreement hA hpB hpA (Eventually.of_forall hBA)).trans hAS
    filter_upwards [hBS, hD.isClosed.isOpen_compl.mem_nhds (fun hz ↦ hpM (hDM hz))]
      with z hz hzD
    simpa only [C, mem_union, show z ∉ D from hzD, or_false] using hz
  have hCT : C ∩ T = {p} := by
    apply Subset.antisymm
    · rintro z ⟨hzB | hzD, hzT⟩
      · exact Iff.mp (hAsub (hBA hzB)).2.2 ⟨(hAsub (hBA hzB)).1, hzT⟩
      · exact (hOT (hQO (hDM hzD)) hzT).elim
    · rintro z (rfl : z = p)
      exact ⟨Or.inl hpB.1, hpT.1⟩
  have hsingle : CrossesOnce T C :=
    ⟨p, (inter_comm T C).trans hCT, U, hfront.trans hCS.symm, hcross⟩
  have hclosed : closedBall p (r / 2) ⊆ {x, y}ᶜ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrxy
  have hxB : x ∉ closedBall p (r / 2) := fun hz ↦ hclosed hz (by simp)
  have hyB : y ∉ closedBall p (r / 2) := fun hz ↦ hclosed hz (by simp)
  have hCB' := hCB.trans ball_subset_closedBall
  have hinside := subset_closure.trans (hC.closure_inside_subset_closedBall hCc hCB')
  exact hsingle.not_iff_mem_inside hC hCc hT
    (fun hz ↦ hxB (hCB' hz)) (fun hz ↦ hyB (hCB' hz))
    (iff_of_false (fun hz ↦ hxB (hinside hz)) (fun hz ↦ hyB (hinside hz)))
