module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPathConnected_compl_closedBall (h : 1 < Module.rank ℝ E) (x : E) (r : ℝ) :
    IsPathConnected (closedBall x r)ᶜ := by
  obtain hr | hr := lt_or_ge r 0
  · simpa [closedBall_eq_empty.2 hr] using isPathConnected_univ
  let f : E × ℝ → E := fun p ↦ x + p.2 • p.1
  have hpc : IsPathConnected (sphere (0 : E) 1 ×ˢ Ioi r) :=
    (isPathConnected_sphere h 0 zero_le_one).prod <| (convex_Ioi r).isPathConnected ⟨r + 1, by simp⟩
  refine (show f '' (sphere (0 : E) 1 ×ˢ Ioi r) = (closedBall x r)ᶜ from ?_) ▸
    hpc.image (by fun_prop : Continuous f)
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨⟨u, t⟩, hUT, rfl⟩
    obtain ⟨hu : ‖u‖ = 1, ht : r < t⟩ := by simpa [mem_sphere_zero_iff_norm, mem_Ioi] using hUT
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, show f (u, t) = x + t • u from rfl,
      add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (hr.trans ht.le)]
    exact not_le_of_gt ht
  rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hy
  have hy0 : ‖y - x‖ ≠ 0 := (hr.trans_lt hy).ne'
  refine ⟨(‖y - x‖⁻¹ • (y - x), ‖y - x‖), ⟨?_, hy⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hy0]
  unfold f
  rw [smul_smul, mul_inv_cancel₀ hy0, one_smul, add_sub_cancel]

theorem isConnected_compl_closedBall (h : 1 < Module.rank ℝ E) (x : E) (r : ℝ) :
    IsConnected (closedBall x r)ᶜ := (isPathConnected_compl_closedBall h x r).isConnected

theorem isPreconnected_compl_closedBall (h : 1 < Module.rank ℝ E) (x : E) (r : ℝ) :
    IsPreconnected (closedBall x r)ᶜ := (isConnected_compl_closedBall h x r).isPreconnected

end
