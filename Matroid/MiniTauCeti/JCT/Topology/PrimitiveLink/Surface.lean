module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Matroid.MiniTauCeti.JCT.Topology.CrossesOnce
public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Matroid.ForMathlib.Topology.RegularOpen
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Neighborhood
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Planar

/-! # Edge interiors and crossings in topological surfaces -/

@[expose] public section

open Set Topology Filter Metric

variable {X : Type*} [TopologicalSpace X]

/-- An inverse chart centered at `p` with the whole model space as its domain. -/
private theorem exists_plane_chart (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H X] (p : X) :
    ∃ (c : OpenPartialHomeomorph H X), c.source = univ ∧ c 0 = p := by
  let k := chartAt H p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (k.open_target.mem_nhds
    (k.map_source (mem_chart_source H p)))
  let b := OpenPartialHomeomorph.univBall (E := H) (k p) r
  have hb : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have him : b.target ⊆ k.target := by
    rwa [show b.target = _ from OpenPartialHomeomorph.univBall_target (k p) hr]
  refine ⟨b.trans k.symm, eq_univ_of_forall (fun z ↦ ?_), ?_⟩
  · have hz : z ∈ b.source := hb ▸ mem_univ z
    exact ⟨hz, him (b.map_source hz)⟩
  · change k.symm (b 0) = p
    rw [show b 0 = k p from OpenPartialHomeomorph.univBall_apply_zero ..]
    exact k.left_inv (mem_chart_source H p)

private theorem exists_chart_sublink [T2Space X] {H : Type*} [TopologicalSpace H]
    {L : Set X} {a b : X} (hL : IsPrimitiveLink L a b) (c : OpenPartialHomeomorph H X)
    (hs : c.source = univ) {z : H} (hz : c z ∈ L \ {a, b}) :
    ∃ A u v, IsPrimitiveLink A u v ∧ z ∈ A \ {u, v} ∧ A =ᶠ[𝓝 z] c ⁻¹' L := by
  have hcs : z ∈ c.source := hs ▸ mem_univ z
  obtain ⟨B, x, y, hB, -, hsub, hpB, hg⟩ := hL.exists_sublink_mem_nhds hz
    (c.open_target.mem_nhds (c.map_source hcs))
  have hBt : B ⊆ c.target := hsub.trans inter_subset_right
  have hinj := c.symm.injOn.mono hBt
  refine ⟨c.symm '' B, c.symm x, c.symm y, hB.image (c.symm.continuousOn.mono hBt) hinj,
    ⟨⟨c z, hpB.1, c.left_inv hcs⟩, ?_⟩, ?_⟩
  · rw [← c.left_inv hcs]
    rintro (hx | hy)
    · exact hpB.2 (Or.inl (hinj hpB.1 hB.left_mem hx))
    · exact hpB.2 (Or.inr (hinj hpB.1 hB.right_mem hy))
  · filter_upwards [(c.continuousAt hcs).eventually hg] with w hw
    have hws : w ∈ c.source := hs ▸ mem_univ w
    change w ∈ c.symm '' B ↔ c w ∈ L
    rw [← hw]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rwa [c.right_inv (hBt ht)]
    · exact fun ht ↦ ⟨c w, ht, c.left_inv hws⟩

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Fact (Module.finrank ℝ H = 2)] [T2Space X] [ChartedSpace H X]

include H

/-- A single interior crossing of two primitive links in a surface is symmetric. -/
theorem Set.CrossesOnce.symm_of_isPrimitiveLink {L M : Set X} {a b x y : X}
    (h : CrossesOnce M L) (hL : IsPrimitiveLink L a b) (hM : IsPrimitiveLink M x y)
    (ha : a ∉ M) (hb : b ∉ M) (hx : x ∉ L) (hy : y ∉ L) : CrossesOnce L M := by
  obtain ⟨p, heq, hc⟩ := h
  obtain ⟨c, hs, z0⟩ := exists_plane_chart H p
  subst p
  have hp := hc.mem_inter
  obtain ⟨A, a', b', hA, hpA, hgA⟩ := exists_chart_sublink hL c hs
    ⟨hp.2, by rintro (he | he); exact ha (he ▸ hp.1); exact hb (he ▸ hp.1)⟩
  obtain ⟨B, x', y', hB, hpB, hgB⟩ := exists_chart_sublink hM c hs
    ⟨hp.1, by rintro (he | he); exact hx (he ▸ hp.2); exact hy (he ▸ hp.2)⟩
  have hf := c.isOpenEmbedding hs
  obtain ⟨U, hg, hu⟩ := (hf.straddlesAt_preimage_iff.mpr hc).congr hgB.symm hgA.symm
  have hi : A ∩ B =ᶠ[𝓝 (0 : H)] {0} := by
    refine (hgA.inter hgB).trans ?_
    rw [← preimage_inter, inter_comm L M, heq]
    exact Eventually.of_forall fun w ↦ hf.injective.eq_iff
  obtain ⟨V, hV, hv⟩ := hA.exists_reverse_boundaryCrossing hB hpA hpB hi hg hu
  exact ⟨c 0, (inter_comm L M).trans heq,
    hf.straddlesAt_preimage_iff.mp ((Set.StraddlesAt.of_mem_boundaryCrossings hV hv).congr hgA hgB)⟩

/-- In a surface a link has two connected sides in arbitrarily small neighborhoods of
each interior point. Both sides approach every link point in that neighborhood. -/
theorem IsPrimitiveLink.exists_local_partition_surface {L N : Set X} {a b p : X}
    (hL : IsPrimitiveLink L a b) (hp : p ∈ L \ {a, b}) (hN : N ∈ 𝓝 p) :
    ∃ W A B : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ IsOpen A ∧ IsOpen B ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ W \ L = A ∪ B ∧
      W ∩ L ⊆ frontier A ∩ frontier B := by
  obtain ⟨c, hs, rfl⟩ := exists_plane_chart H p
  have hf := c.isOpenEmbedding hs
  obtain ⟨K, x, y, hK, hpK, hg⟩ := exists_chart_sublink hL c hs hp
  obtain ⟨W, A, B, hWo, hzW, hWN, hAo, hBo, hA, hB, hd, hc, hfr⟩ :=
    hK.exists_local_partition_frontier hpK
      (inter_mem (hf.continuous.continuousAt.preimage_mem_nhds hN) hg)
  have hfront {D : Set H} {z : H} (hz : z ∈ frontier D) : c z ∈ frontier (c '' D) := by
    change z ∈ c ⁻¹' frontier (c '' D)
    rwa [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      hf.injective.preimage_image]
  refine ⟨c '' W, c '' A, c '' B, hf.isOpenMap _ hWo, mem_image_of_mem _ hzW,
    image_subset_iff.mpr (hWN.trans inter_subset_left), hf.isOpenMap _ hAo, hf.isOpenMap _ hBo,
    hA.image _ hf.continuous.continuousOn, hB.image _ hf.continuous.continuousOn,
    ?_, ?_, ?_⟩
  · exact (Set.disjoint_image_iff hf.injective).mpr hd
  · have hdiff : W \ c ⁻¹' L = W \ K := by
      ext z
      exact and_congr_right fun hz ↦ not_congr (hWN hz).2.symm
    rw [← image_sdiff_preimage, hdiff, hc, image_union]
  · rintro q ⟨⟨z, hz, rfl⟩, hq⟩
    have h := hfr ⟨hz, (hWN hz).2.mpr hq⟩
    exact ⟨hfront h.1, hfront h.2⟩

/-- Two local sides of a link label the inside and exterior of a regular open region
where its frontier is locally contained in the link. -/
theorem IsPrimitiveLink.frontier_eventuallyEq_and_preconnectedSidesAt {L U : Set X} {a b p : X}
    (hL : IsPrimitiveLink L a b) (hp : p ∈ L \ {a, b})
    (hreg : interior (closure U) = U) (hpF : p ∈ frontier U)
    (hlocal : ∀ᶠ q in 𝓝 p, q ∈ frontier U → q ∈ L) :
    frontier U =ᶠ[𝓝 p] L ∧ PreconnectedSidesAt U p := by
  have hU : IsOpen U := hreg ▸ isOpen_interior
  have hE : IsOpen (interior Uᶜ) := isOpen_interior
  have hUE : Disjoint U (interior Uᶜ) := disjoint_compl_right.mono_right interior_subset
  have hpU := frontier_subset_closure hpF
  have hpE : p ∈ closure (interior Uᶜ) :=
    (hU.interior_closure_eq_iff_frontier_subset.mp hreg) hpF
  have parts (N : Set X) (hN : N ∈ 𝓝 p) :
      ∃ W ∈ 𝓝 p, W ⊆ N ∧ W ∩ L ⊆ frontier U ∧
        IsPreconnected (W ∩ U) ∧ IsPreconnected (W ∩ interior Uᶜ) := by
    obtain ⟨W, A, B, hWo, hpW, hWN, -, -, hA, hB, -, hcov, hfr⟩ :=
      hL.exists_local_partition_surface H hp (inter_mem hN hlocal)
    have dis : Disjoint (W \ L) (frontier U) :=
      disjoint_left.mpr fun _ h hF ↦ h.2 ((hWN h.1).2 hF)
    rw [hcov] at dis
    have side {D : Set X} (hD : IsConnected D) (hd : Disjoint D (frontier U)) :
        D ⊆ U ∨ D ⊆ interior Uᶜ := by
      simpa only [hU.interior_eq] using hD.isPreconnected.disjoint_frontier_iff.mp hd
    have meets {D : Set X} (hD : IsOpen D) (hpD : p ∈ closure D) : ((W \ L) ∩ D).Nonempty := by
      obtain ⟨q, hqW, hqD⟩ := mem_closure_iff_nhds.mp hpD W (hWo.mem_nhds hpW)
      by_cases hq : q ∈ L
      · obtain ⟨t, htD, htA⟩ := mem_closure_iff_nhds.mp
          (frontier_subset_closure (hfr ⟨hqW, hq⟩).1) D (hD.mem_nhds hqD)
        exact ⟨t, hcov.ge (Or.inl htA), htD⟩
      · exact ⟨q, ⟨hqW, hq⟩, hqD⟩
    have assign {A B : Set X} (hc : W \ L = A ∪ B)
        (hinc : W ∩ L ⊆ frontier A ∩ frontier B) (ha : A ⊆ U) (hb : B ⊆ interior Uᶜ) :
        W ∩ L ⊆ frontier U ∧ W ∩ U = A ∧ W ∩ interior Uᶜ = B := by
      have hF : W ∩ L ⊆ frontier U := by
        intro z hz
        rw [frontier_eq_closure_inter_closure]
        exact ⟨closure_mono ha (frontier_subset_closure (hinc hz).1),
          closure_mono (hb.trans interior_subset) (frontier_subset_closure (hinc hz).2)⟩
      refine ⟨hF, Subset.antisymm ?_ (fun z hz ↦ ⟨(hc.ge (Or.inl hz)).1, ha hz⟩),
        Subset.antisymm ?_ (fun z hz ↦ ⟨(hc.ge (Or.inr hz)).1, hb hz⟩)⟩
      · intro z hz
        have hn : z ∉ L := fun h ↦ (disjoint_frontier_iff_isOpen.mpr hU).notMem_of_mem_right
          hz.2 (hF ⟨hz.1, h⟩)
        exact (hc.le ⟨hz.1, hn⟩).resolve_right (fun h ↦ hUE.notMem_of_mem_left hz.2 (hb h))
      · intro z hz
        have hn : z ∉ L := fun h ↦ (show z ∈ (closure U)ᶜ from (interior_compl (s := U)) ▸ hz.2)
          (frontier_subset_closure (hF ⟨hz.1, h⟩))
        exact (hc.le ⟨hz.1, hn⟩).resolve_left (fun h ↦ hUE.notMem_of_mem_right hz.2 (ha h))
    refine ⟨W, hWo.mem_nhds hpW, hWN.trans inter_subset_left, ?_⟩
    rcases side hA (dis.mono_left subset_union_left) with ha | ha <;>
      rcases side hB (dis.mono_left subset_union_right) with hb | hb
    · obtain ⟨q, hq, hqE⟩ := meets hE hpE
      exact (hUE.notMem_of_mem_right hqE ((union_subset ha hb) (hcov.le hq))).elim
    · obtain ⟨hF, hi, ho⟩ := assign hcov hfr ha hb
      exact ⟨hF, hi ▸ hA.isPreconnected, ho ▸ hB.isPreconnected⟩
    · obtain ⟨hF, hi, ho⟩ := assign (hcov.trans (union_comm ..))
          (fun z hz ↦ ⟨(hfr hz).2, (hfr hz).1⟩) hb ha
      exact ⟨hF, hi ▸ hB.isPreconnected, ho ▸ hA.isPreconnected⟩
    · obtain ⟨q, hq, hqU⟩ := meets hU hpU
      exact (hUE.notMem_of_mem_left hqU ((union_subset ha hb) (hcov.le hq))).elim
  constructor
  · obtain ⟨W, hW, -, hF, -, -⟩ := parts univ (by simp)
    filter_upwards [hW, hlocal] with q hq hqL using ⟨hqL, fun h ↦ hF ⟨hq, h⟩⟩
  · intro N hN
    obtain ⟨W, hW, hWN, -, hi, ho⟩ := parts N hN
    exact ⟨W, hW, hWN, hU.interior_eq.symm ▸ hi, ho⟩
