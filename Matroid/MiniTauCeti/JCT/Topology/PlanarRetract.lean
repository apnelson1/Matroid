module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Matroid.MiniTauCeti.JCT.Topology.Circle
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent
import Matroid.MiniTauCeti.JCT.Topology.ExteriorComponent
import Matroid.MiniTauCeti.JCT.Topology.Homotopy.Contractible

/-!
# Complements of bounded planar retracts

A bounded retract of the complex plane has path-connected complement. The proof excludes bounded
complementary components by constructing a retraction of the plane onto a circle. The circle
obstruction follows from its fundamental group.
-/

@[expose] public section

open Set Topology Metric

attribute [local instance] Complex.finrank_real_complex_fact

private theorem complex_surjective_of_eqOn_compl_isBounded {g : ℂ → ℂ} (hg : Continuous g)
    {U : Set ℂ} (hU : Bornology.IsBounded U) (hfix : EqOn g id Uᶜ) :
    Function.Surjective g := by
  intro p
  by_contra h
  have havoid (z : ℂ) : g z ≠ p := fun hz ↦ h ⟨z, hz⟩
  obtain ⟨R, hR⟩ := (hU.union (Bornology.isBounded_singleton (x := p))).subset_ball p
  have hRpos : 0 < R := by simpa using hR (Or.inr (mem_singleton p))
  let i : C(Circle, ℂ) := ⟨fun u ↦ p + R • (u : ℂ), by fun_prop⟩
  have houtside (u : Circle) : i u ∉ U := by
    intro hu
    have hball := hR (Or.inl hu)
    have hnorm : ‖(i u) - p‖ = R := by
      simp [i, Real.norm_eq_abs, abs_of_pos hRpos]
    rw [Metric.mem_ball, dist_eq_norm, hnorm] at hball
    exact (lt_irrefl R) hball
  let q : ℂ → ℂ := fun z ↦ g z - p
  have hq (z : ℂ) : q z ≠ 0 := sub_ne_zero.mpr (havoid z)
  have hqc : Continuous q := hg.sub continuous_const
  let n : C(ℂ, Circle) :=
    ⟨fun z ↦ ⟨‖q z‖⁻¹ • q z, by
        apply mem_sphere_zero_iff_norm.mpr
        simp [norm_ne_zero_iff.mpr (hq z)]⟩,
      by
        apply Continuous.subtype_mk
        exact (hqc.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr (hq z)).smul hqc⟩
  have hni : n.comp i = ContinuousMap.id Circle := by
    ext u
    have hgi : g (i u) = i u := hfix (houtside u)
    have hqi : q (i u) = R • (u : ℂ) := by
      change g (i u) - p = R • (u : ℂ)
      rw [hgi]
      simp [i]
    change ‖q (i u)‖⁻¹ • q (i u) = (u : ℂ)
    rw [hqi]
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    simp [Real.norm_eq_abs, abs_of_pos hRpos, hRc]
  exact Circle.not_contractibleSpace (ContractibleSpace.of_homotopy_retract i n (by rw [hni]))

/-- A continuous map of a real normed plane that is the identity outside a bounded set
is surjective. -/
theorem Continuous.surjective_of_eqOn_compl_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {g : E → E} (hg : Continuous g) {U : Set E} (hU : Bornology.IsBounded U)
    (hfix : EqOn g id Uᶜ) : Function.Surjective g := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let e : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    ((Fact.out : Module.finrank ℝ E = 2).trans Complex.finrank_real_complex.symm)
  have hs := complex_surjective_of_eqOn_compl_isBounded
    (e.continuous.comp (hg.comp e.symm.continuous))
    (e.toContinuousLinearMap.lipschitzWith.isBounded_image hU) (by
      intro z hz
      have hzU : e.symm z ∉ U := fun h ↦ hz ⟨e.symm z, h, e.apply_symm_apply z⟩
      simp only [Function.comp_apply, hfix hzU, e.apply_symm_apply, id_eq])
  intro y
  obtain ⟨z, hz⟩ := hs (e y)
  exact ⟨e.symm z, e.injective hz⟩

namespace Bornology.IsBounded

/-- The complement of a bounded planar retract is path connected. -/
theorem isPathConnected_compl_of_retract {K : Set ℂ} (hK : IsBounded K)
    {r : ℂ → ℂ} (hr : Continuous r) (hrange : range r ⊆ K)
    (hfix : EqOn r id K) : IsPathConnected Kᶜ := by
  classical
  have hKclosed : IsClosed K := by
    have heq : K = {z | r z = z} := by
      ext z
      constructor
      · intro hz
        exact hfix hz
      · intro hz
        rw [← hz]
        exact hrange ⟨z, rfl⟩
    rw [heq]
    exact isClosed_eq hr continuous_id
  have hcomp (p : ℂ) (hp : p ∉ K) :
      ¬ IsBounded (connectedComponentIn Kᶜ p) := by
    let U := connectedComponentIn Kᶜ p
    have hpU : p ∈ U := mem_connectedComponentIn hp
    intro hU
    let g : ℂ → ℂ := U.piecewise r id
    have hfr : frontier U ⊆ K := hKclosed.frontier_connectedComponentIn_compl_subset
    have hg : Continuous g :=
      Continuous.piecewise (fun z hz ↦ hfix (hfr hz)) hr continuous_id
    have havoid (z : ℂ) : g z ≠ p := by
      by_cases hz : z ∈ U
      · have hzK : g z ∈ K := by
          change U.piecewise r id z ∈ K
          rw [piecewise_eq_of_mem (hi := hz)]
          exact hrange ⟨z, rfl⟩
        exact fun h ↦ hp (h ▸ hzK)
      · have hgz : g z = z := by simp [g, piecewise_eq_of_notMem (hi := hz)]
        exact fun h ↦ hz ((hgz.symm.trans h) ▸ hpU)
    obtain ⟨z, hz⟩ := hg.surjective_of_eqOn_compl_isBounded hU
      (fun z hz ↦ by simp [g, show z ∉ U from hz]) p
    exact havoid z hz
  obtain ⟨x, hx, -⟩ := exists_unbounded_connectedComponentIn_compl hK
  have hall : Kᶜ = connectedComponentIn Kᶜ x := by
    apply Subset.antisymm
    · intro y hy
      have hxy := unbounded_connectedComponentIn_compl_eq hK
        (by rw [Complex.rank_real_complex]; norm_num) (hcomp y hy) (hcomp x hx)
      exact hxy ▸ mem_connectedComponentIn hy
    · exact connectedComponentIn_subset _ _
  apply hKclosed.isOpen_compl.isConnected_iff_isPathConnected.mp
  rw [hall]
  exact isConnected_connectedComponentIn_iff.mpr hx

end Bornology.IsBounded
