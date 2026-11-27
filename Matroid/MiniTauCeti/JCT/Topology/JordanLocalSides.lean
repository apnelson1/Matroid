module

public import Matroid.MiniTauCeti.JCT.Topology.CrossesOnce
public import Matroid.MiniTauCeti.JCT.Topology.JordanCurve

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent
import Matroid.MiniTauCeti.JCT.Topology.Janiszewski
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Crossing
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Neighborhood

/-!
# Local sides of a Jordan circuit

Compact planar circuits have connected open relative neighborhoods on each prescribed
complementary component. These assemble into two-sided local partitions, identify the
canonical sides, and give unconditional endpoint separation for a single crossing.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {K W U V : Set E} {p : E}

/-- Two preconnected local pieces must be the restrictions of the two global Jordan regions. -/
theorem IsCircuit.inter_sides_eq_of_local_partition (hK : IsCircuit K) (hc : IsCompact K)
    (hp : p ∈ K) (hW : W ∈ 𝓝 p) (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hcover : W \ K = U ∪ V) :
    (W ∩ hK.inside hc = U ∧ W ∩ hK.outside hc = V) ∨
      (W ∩ hK.inside hc = V ∧ W ∩ hK.outside hc = U) := by
  have hUI : U ⊆ hK.inside hc ∪ hK.outside hc := by
    rw [hK.inside_union_outside hc]
    exact fun z hz ↦ (hcover.ge (Or.inl hz)).2
  have hVI : V ⊆ hK.inside hc ∪ hK.outside hc := by
    rw [hK.inside_union_outside hc]
    exact fun z hz ↦ (hcover.ge (Or.inr hz)).2
  have hUne : (W ∩ hK.inside hc).Nonempty :=
    mem_closure_iff_nhds.mp (frontier_subset_closure ((hK.frontier_inside hc).symm ▸ hp)) W hW
  have hVne : (W ∩ hK.outside hc).Nonempty :=
    mem_closure_iff_nhds.mp (frontier_subset_closure ((hK.frontier_outside hc).symm ▸ hp)) W hW
  have hsame {S : Set E} (hS : W \ K ⊆ S) {T : Set E}
      (hT : T ⊆ Kᶜ) (hST : Disjoint S T) (hne : (W ∩ T).Nonempty) : False := by
    obtain ⟨z, hzW, hzT⟩ := hne
    exact hST.notMem_of_mem_left (hS ⟨hzW, hT hzT⟩) hzT
  have heq {A B : Set E} (hAB : W \ K = A ∪ B)
      (hAI : A ⊆ hK.inside hc) (hBO : B ⊆ hK.outside hc) :
      W ∩ hK.inside hc = A ∧ W ∩ hK.outside hc = B := by
    constructor
    · apply Subset.antisymm
      · intro z hz
        exact (hAB.le ⟨hz.1, hK.inside_subset_compl hc hz.2⟩).resolve_right
          (fun hzB ↦ (hK.inside_disjoint_outside hc).notMem_of_mem_left hz.2 (hBO hzB))
      · exact fun z hz ↦ ⟨(hAB.ge (Or.inl hz)).1, hAI hz⟩
    · apply Subset.antisymm
      · intro z hz
        exact (hAB.le ⟨hz.1, hK.outside_subset_compl hc hz.2⟩).resolve_left
          (fun hzA ↦ (hK.inside_disjoint_outside hc).notMem_of_mem_right hz.2 (hAI hzA))
      · exact fun z hz ↦ ⟨(hAB.ge (Or.inr hz)).1, hBO hz⟩
  rcases hU.subset_or_subset (hK.inside_isOpen hc) (hK.outside_isOpen hc)
    (hK.inside_disjoint_outside hc) hUI with hUi | hUo <;>
    rcases hV.subset_or_subset (hK.inside_isOpen hc) (hK.outside_isOpen hc)
      (hK.inside_disjoint_outside hc) hVI with hVi | hVo
  · exact (hsame (hcover ▸ union_subset hUi hVi) (hK.outside_subset_compl hc)
      (hK.inside_disjoint_outside hc) hVne).elim
  · exact Or.inl (heq hcover hUi hVo)
  · exact Or.inr (heq (hcover.trans (union_comm U V)) hVi hUo)
  · exact (hsame (hcover ▸ union_subset hUo hVo) (hK.inside_subset_compl hc)
      (hK.inside_disjoint_outside hc).symm hUne).elim

/-- A local partition into two preconnected pieces gives preconnected canonical sides. -/
theorem IsCircuit.preconnected_inter_sides_of_local_partition (hK : IsCircuit K)
    (hc : IsCompact K) (hp : p ∈ K) (hW : W ∈ 𝓝 p)
    (hU : IsPreconnected U) (hV : IsPreconnected V) (hcover : W \ K = U ∪ V) :
    IsPreconnected (W ∩ hK.inside hc) ∧ IsPreconnected (W ∩ hK.outside hc) := by
  obtain ⟨hi, ho⟩ | ⟨hi, ho⟩ :=
    hK.inter_sides_eq_of_local_partition hc hp hW hU hV hcover
  · exact ⟨hi ▸ hU, ho ▸ hV⟩
  · exact ⟨hi ▸ hV, ho ▸ hU⟩

/-- Open relative neighborhoods on the two Jordan sides assemble into an ambient local
partition. The two relative neighborhoods may be chosen independently. -/
theorem IsCircuit.exists_local_partition_of_mem_nhdsWithin (hK : IsCircuit K) (hc : IsCompact K)
    (hp : p ∈ K) {N : Set E} (hN : N ∈ 𝓝 p)
    (hUo : IsOpen U) (hVo : IsOpen V)
    (hUi : U ⊆ hK.inside hc ∩ N) (hVo' : V ⊆ hK.outside hc ∩ N)
    (hUn : U ∈ 𝓝[hK.inside hc] p) (hVn : V ∈ 𝓝[hK.outside hc] p) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ W \ K = U ∪ V ∧
      Disjoint U V ∧ p ∈ frontier U ∩ frontier V := by
  obtain ⟨G, hG, hGU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hUn
  obtain ⟨H, hH, hHV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hVn
  let W := interior (U ∪ V ∪ (K ∩ N))
  have hWU : U ⊆ W := interior_maximal
    (fun z hz ↦ Or.inl (Or.inl hz)) hUo
  have hWV : V ⊆ W := interior_maximal
    (fun z hz ↦ Or.inl (Or.inr hz)) hVo
  have hpW : p ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (inter_mem hG hH) hN)
    rintro z ⟨⟨hzG, hzH⟩, hzN⟩
    by_cases hzK : z ∈ K
    · exact Or.inr ⟨hzK, hzN⟩
    rcases hK.mem_inside_or_mem_outside hc hzK with hzi | hzo
    · exact Or.inl (Or.inl (hGU ⟨hzG, hzi⟩))
    · exact Or.inl (Or.inr (hHV ⟨hzH, hzo⟩))
  have hcl {R A : Set E} (hpR : p ∈ closure R) (G : Set E) (hG : G ∈ 𝓝 p)
      (hGA : G ∩ R ⊆ A) : p ∈ closure A := by
    apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨z, ⟨hzO, hzG⟩, hzR⟩ :=
      mem_closure_iff_nhds.mp hpR (O ∩ G) (inter_mem hO hG)
    exact ⟨z, hzO, hGA ⟨hzG, hzR⟩⟩
  refine ⟨W, isOpen_interior, hpW, ?_, ?_,
    (hK.inside_disjoint_outside hc).mono (hUi.trans inter_subset_left)
      (hVo'.trans inter_subset_left), ?_, ?_⟩
  · intro z hz
    rcases interior_subset hz with (hzU | hzV) | hzK
    · exact (hUi hzU).2
    · exact (hVo' hzV).2
    · exact hzK.2
  · apply Subset.antisymm
    · rintro z ⟨hzW, hzK⟩
      exact (interior_subset hzW).resolve_right (fun h ↦ hzK h.1)
    · rintro z (hzU | hzV)
      · exact ⟨hWU hzU, hK.inside_subset_compl hc (hUi hzU).1⟩
      · exact ⟨hWV hzV, hK.outside_subset_compl hc (hVo' hzV).1⟩
  · exact ⟨hcl (frontier_subset_closure ((hK.frontier_inside hc).symm ▸ hp)) G hG hGU,
      fun hz ↦ hK.inside_subset_compl hc (hUi (interior_subset hz)).1 hp⟩
  · exact ⟨hcl (frontier_subset_closure ((hK.frontier_outside hc).symm ▸ hp)) H hH hHV,
      fun hz ↦ hK.outside_subset_compl hc (hVo' (interior_subset hz)).1 hp⟩

/-- Every complementary component of a compact planar circuit has connected open relative
neighborhoods at each point of the circuit. -/
theorem IsCircuit.exists_connected_nhdsWithin_compl (hK : IsCircuit K) (hc : IsCompact K)
    (hp : p ∈ K) {q : E} (hq : q ∉ K) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ U, IsOpen U ∧ IsConnected U ∧ U ⊆ connectedComponentIn Kᶜ q ∩ N ∧
      U ∈ 𝓝[connectedComponentIn Kᶜ q] p := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let : SeparableSpace K := hc.isSeparable.separableSpace
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨D, a, b, hD, -, hDK, hpD, hsmall⟩ :=
    hK.exists_complementary_sublink hc hp (ball_mem_nhds p hε)
  let A := sphere p ε ∪ D
  have hAc : IsCompact A := (isCompact_sphere p ε).union hD.isCompact
  have hpA : p ∉ A := by simp [A, hpD, ne_of_lt hε]
  have hKA : K ∩ A = D := by
    apply Subset.antisymm
    · rintro z ⟨hzK, hzS | hzD⟩
      · by_contra hzD
        exact (hsmall ⟨hzK, hzD⟩).ne hzS
      · exact hzD
    · exact fun z hz ↦ ⟨hDK hz, Or.inr hz⟩
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp
    (hAc.isClosed.isOpen_compl.mem_nhds hpA)
  let R := connectedComponentIn Kᶜ q
  have hRo : IsOpen R := hc.isClosed.isOpen_compl.connectedComponentIn
  have hpR : p ∈ closure R := by
    rcases hK.connectedComponentIn_eq_inside_or_outside hc hq with hi | ho
    · change p ∈ closure (connectedComponentIn Kᶜ q)
      rw [hi]
      exact frontier_subset_closure ((hK.frontier_inside hc).symm ▸ hp)
    · change p ∈ closure (connectedComponentIn Kᶜ q)
      rw [ho]
      exact frontier_subset_closure ((hK.frontier_outside hc).symm ▸ hp)
  obtain ⟨x₀, hxδ, hxR⟩ := mem_closure_iff_nhds.mp hpR
    (ball p (min δ ε)) (ball_mem_nhds p (lt_min hδ hε))
  have hxε : x₀ ∈ ball p ε := (ball_subset_ball (min_le_right ..)) hxδ
  have hxA : x₀ ∈ Aᶜ := hδA ((ball_subset_ball (min_le_left ..)) hxδ)
  have hxK : x₀ ∈ Kᶜ := connectedComponentIn_subset _ _ hxR
  let C := connectedComponentIn (K ∪ A)ᶜ x₀
  have hxC : x₀ ∈ C := mem_connectedComponentIn (by simpa only [compl_union] using
    (show x₀ ∈ Kᶜ ∩ Aᶜ from ⟨hxK, hxA⟩))
  have hCR : C ⊆ R := by
    calc C ⊆ connectedComponentIn Kᶜ x₀ :=
          connectedComponentIn_mono _ (compl_subset_compl.mpr subset_union_left)
         _ = R := (connectedComponentIn_eq hxR).symm
  have hCball : C ⊆ ball p ε := by
    have hd : Disjoint C (frontier (ball p ε)) := by
      apply disjoint_left.mpr
      intro z hz hzfr
      exact connectedComponentIn_subset (K ∪ A)ᶜ x₀ hz
        (Or.inr (Or.inl (frontier_ball_subset_sphere hzfr)))
    rcases isPreconnected_connectedComponentIn.disjoint_frontier_iff.mp hd with hi | ho
    · exact hi.trans interior_subset
    · exact (interior_subset (ho hxC) hxε).elim
  have hδC : R ∩ ball p (min δ ε) ⊆ C := by
    intro z hz
    apply (hc.mem_connectedComponentIn_compl_union_iff hAc
      (hKA ▸ hD.isConnected.isPreconnected)).mpr
    refine ⟨?_, ?_⟩
    · rw [← connectedComponentIn_eq hxR]
      exact hz.1
    · exact (convex_ball p (min δ ε)).isPreconnected.subset_connectedComponentIn hxδ
        ((ball_subset_ball (min_le_left ..)).trans hδA) hz.2
  let U := connectedComponentIn (R ∩ ball p ε) x₀
  have hCU : C ⊆ U := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hxC (subset_inter hCR hCball)
  refine ⟨U, (hRo.inter isOpen_ball).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ⟨hxR, hxε⟩,
    (connectedComponentIn_subset _ _).trans (inter_subset_inter_right _ hεN), ?_⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  exact ⟨ball p (min δ ε), ball_mem_nhds p (lt_min hδ hε),
    fun z hz ↦ hCU (hδC ⟨hz.2, hz.1⟩)⟩

/-- A compact planar circuit partitions arbitrarily small open neighborhoods into two
connected open sides. -/
theorem IsCircuit.exists_local_partition (hK : IsCircuit K) (hc : IsCompact K)
    (hp : p ∈ K) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ W U V : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ W \ K = U ∪ V ∧ p ∈ frontier U ∩ frontier V := by
  obtain ⟨i, hi⟩ := hK.inside_nonempty hc
  obtain ⟨o, ho⟩ := hK.outside_nonempty hc
  obtain ⟨U, hUo, hU, hUi, hUn⟩ :=
    hK.exists_connected_nhdsWithin_compl hc hp (hK.inside_subset_compl hc hi) hN
  obtain ⟨V, hVo, hV, hVi, hVn⟩ :=
    hK.exists_connected_nhdsWithin_compl hc hp (hK.outside_subset_compl hc ho) hN
  rw [← hK.inside_eq_connectedComponentIn hc hi] at hUi hUn
  rw [← hK.outside_eq_connectedComponentIn hc ho] at hVi hVn
  obtain ⟨W, hWo, hpW, hWN, hcover, hdis, hpfr⟩ :=
    hK.exists_local_partition_of_mem_nhdsWithin hc hp hN hUo hVo hUi hVi hUn hVn
  exact ⟨W, U, V, hWo, hpW, hWN, hUo, hVo, hU, hV, hdis, hcover, hpfr⟩

/-- The canonical Jordan sides have preconnected restrictions in arbitrarily small
neighborhoods of each circuit point. -/
theorem IsCircuit.exists_preconnected_inter_sides (hK : IsCircuit K) (hc : IsCompact K)
    (hp : p ∈ K) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ N ∧ IsPreconnected (W ∩ hK.inside hc) ∧
      IsPreconnected (W ∩ hK.outside hc) := by
  obtain ⟨W, U, V, hWo, hpW, hWN, -, -, hU, hV, -, hcover, -⟩ :=
    hK.exists_local_partition hc hp hN
  exact ⟨W, hWo.mem_nhds hpW, hWN,
    hK.preconnected_inter_sides_of_local_partition hc hp (hWo.mem_nhds hpW)
      hU.isPreconnected hV.isPreconnected hcover⟩

/-- Crossing a compact planar circuit once places the link endpoints on opposite canonical
sides. The primitive link may be a loop. -/
theorem Set.CrossesOnce.not_iff_mem_inside {L : Set E} {x y : E}
    (h : CrossesOnce L K) (hK : IsCircuit K) (hc : IsCompact K)
    (hL : IsPrimitiveLink L x y) (hx : x ∉ K) (hy : y ∉ K) :
    ¬ (x ∈ hK.inside hc ↔ y ∈ hK.inside hc) := by
  apply h.not_iff_mem hL (hK.frontier_inside hc) hx hy
  intro p hp N hN
  obtain ⟨W, hW, hWN, hi, ho⟩ := hK.exists_preconnected_inter_sides hc hp.2 hN
  exact ⟨W, hW, hWN, by simpa only [(hK.inside_isOpen hc).interior_eq] using hi,
    by simpa only [hK.interior_compl_inside hc] using ho⟩
