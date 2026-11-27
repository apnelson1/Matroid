module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Matroid.MiniTauCeti.JCT.Analysis.Complex.Logarithm
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent
import Matroid.MiniTauCeti.JCT.Topology.ExteriorComponent
import Matroid.MiniTauCeti.JCT.Topology.PlanarRetract

/-!
# Compact Janiszewski separation

Two compact subsets of a real normed plane with preconnected intersection cannot jointly
separate points that neither separates. The complex-plane proof characterizes complementary
components by continuous logarithms of two-point quotients.
-/

@[expose] public section

open Set Topology

attribute [local instance] Complex.finrank_real_complex_fact

namespace Complex

private theorem mem_component_of_log_of_bounded {K : Set ℂ} (hK : IsClosed K)
    {x y : ℂ} (hx : x ∉ K) (hy : y ∉ K) (F : C(ℂ, ℂ))
    (hF : ∀ z ∈ K, exp (F z) = (z - x) / (z - y))
    (hbounded : Bornology.IsBounded (connectedComponentIn Kᶜ x)) :
    y ∈ connectedComponentIn Kᶜ x := by
  classical
  by_contra hyU
  let U := connectedComponentIn Kᶜ x
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hfr : frontier U ⊆ K := hK.frontier_connectedComponentIn_compl_subset
  let g : ℂ → ℂ := U.piecewise (fun z ↦ (z - y) * exp (F z)) (fun z ↦ z - x)
  have hagree : ∀ z ∈ frontier U, (z - y) * exp (F z) = z - x := by
    intro z hz
    have hzy : z - y ≠ 0 := sub_ne_zero.mpr (fun he ↦ hy (he ▸ hfr hz))
    rw [hF z (hfr hz)]
    field_simp
  have hg : Continuous g := Continuous.piecewise hagree
    ((continuous_id.sub continuous_const).mul (continuous_exp.comp F.continuous))
    (continuous_id.sub continuous_const)
  have hzero (z : ℂ) : g z ≠ 0 := by
    by_cases hz : z ∈ U
    · rw [show g z = (z - y) * exp (F z) by simp [g, hz]]
      exact mul_ne_zero (sub_ne_zero.mpr (fun he ↦ hyU (he ▸ hz))) (exp_ne_zero _)
    · rw [show g z = z - x by simp [g, hz]]
      exact sub_ne_zero.mpr (fun he ↦ hz (he ▸ hxU))
  have hfix : EqOn (fun z ↦ g z + x) id Uᶜ := by
    intro z hz
    simp [g, show z ∉ U from hz]
  obtain ⟨z, hz⟩ := (hg.add continuous_const).surjective_of_eqOn_compl_isBounded
    hbounded hfix x
  exact hzero z (add_right_cancel (show g z + x = 0 + x by simpa using hz))

/-- The two-point logarithm criterion for a compact subset of the complex plane. -/
theorem mem_connectedComponentIn_compl_iff_exists_log {K : Set ℂ} (hK : IsCompact K)
    {x y : ℂ} (hx : x ∉ K) (hy : y ∉ K) :
    y ∈ connectedComponentIn Kᶜ x ↔
      ∃ f : C(K, ℂ), ∀ z : K, exp (f z) = (z.val - x) / (z.val - y) := by
  constructor
  · intro hxy
    have hc := (hK.isClosed.isOpen_compl.connectedComponentIn).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hx)
    exact exists_log_div_of_joinedIn
      ((hc.joinedIn _ hxy _ (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _))
  · rintro ⟨f, hf⟩
    obtain ⟨F, hF⟩ := f.exists_restrict_eq hK.isClosed
    have hlog (z : ℂ) (hz : z ∈ K) : exp (F z) = (z - x) / (z - y) := by
      have he := congrArg (fun q : C(K, ℂ) ↦ q ⟨z, hz⟩) hF
      exact (congrArg exp he).trans (hf ⟨z, hz⟩)
    by_cases hb : Bornology.IsBounded (connectedComponentIn Kᶜ x)
    · exact mem_component_of_log_of_bounded hK.isClosed hx hy F hlog hb
    by_contra hxy
    have hb' : Bornology.IsBounded (connectedComponentIn Kᶜ y) := by
      by_contra hn
      have he := Bornology.unbounded_connectedComponentIn_compl_eq hK.isBounded
        (by rw [rank_real_complex]; norm_num) hb hn
      exact hxy (he ▸ mem_connectedComponentIn hy)
    have hlog' (z : ℂ) (hz : z ∈ K) : exp ((-F) z) = (z - y) / (z - x) := by
      simp only [ContinuousMap.neg_apply, exp_neg, hlog z hz, inv_div]
    have hyx := mem_component_of_log_of_bounded hK.isClosed hy hx (-F) hlog' hb'
    exact hxy ((connectedComponentIn_eq hyx) ▸ mem_connectedComponentIn hy)

/-- Compact Janiszewski separation in the complex plane, including points in the obstacles. -/
theorem connectedComponentIn_compl_union {A B : Set ℂ} (hA : IsCompact A)
    (hB : IsCompact B) (hAB : IsPreconnected (A ∩ B)) (x : ℂ) :
    connectedComponentIn (A ∪ B)ᶜ x =
      connectedComponentIn Aᶜ x ∩ connectedComponentIn Bᶜ x := by
  apply Subset.antisymm
  · exact subset_inter (connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_left))
      (connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_right))
  intro y hy
  have hxA : x ∉ A := connectedComponentIn_nonempty_iff.mp ⟨y, hy.1⟩
  have hxB : x ∉ B := connectedComponentIn_nonempty_iff.mp ⟨y, hy.2⟩
  have hyA : y ∉ A := connectedComponentIn_subset _ _ hy.1
  have hyB : y ∉ B := connectedComponentIn_subset _ _ hy.2
  obtain ⟨fA, hfA⟩ := (mem_connectedComponentIn_compl_iff_exists_log hA hxA hyA).mp hy.1
  obtain ⟨fB, hfB⟩ := (mem_connectedComponentIn_compl_iff_exists_log hB hxB hyB).mp hy.2
  apply (mem_connectedComponentIn_compl_iff_exists_log (hA.union hB)
    (fun h ↦ h.elim hxA hxB) (fun h ↦ h.elim hyA hyB)).mpr
  exact exists_log_union hA.isClosed hB.isClosed hAB
    (g := fun z ↦ (z - x) / (z - y)) fA fB hfA hfB

end Complex

namespace IsCompact

/-- **Compact Janiszewski separation.** For two compact subsets of a real normed plane
with preconnected intersection, each component of the complement of their union is the
intersection of the corresponding complementary components. -/
theorem connectedComponentIn_compl_union {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : IsPreconnected (A ∩ B)) (x : E) :
    connectedComponentIn (A ∪ B)ᶜ x =
      connectedComponentIn Aᶜ x ∩ connectedComponentIn Bᶜ x := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let e : E ≃ₜ ℂ := (ContinuousLinearEquiv.ofFinrankEq
    ((Fact.out : Module.finrank ℝ E = 2).trans Complex.finrank_real_complex.symm)).toHomeomorph
  apply (image_injective.mpr e.injective)
  rw [image_inter e.injective, e.isEmbedding.image_connectedComponentIn,
    e.isEmbedding.image_connectedComponentIn, e.isEmbedding.image_connectedComponentIn,
    e.image_compl, e.image_compl, e.image_compl, image_union]
  apply Complex.connectedComponentIn_compl_union
    (hA.image e.continuous) (hB.image e.continuous)
  rw [← image_inter e.injective]
  exact hAB.image e e.continuous.continuousOn

/-- The pointwise form of compact Janiszewski separation, with no outside-point premises. -/
theorem mem_connectedComponentIn_compl_union_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : IsPreconnected (A ∩ B)) {x y : E} :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x ↔
      y ∈ connectedComponentIn Aᶜ x ∧ y ∈ connectedComponentIn Bᶜ x := by
  rw [hA.connectedComponentIn_compl_union hB hAB]
  rfl

end IsCompact
