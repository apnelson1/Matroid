module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Piecewise

/-!
# Continuous complex logarithms

Paths in a complement supply logarithms of two-point quotients. Logarithms on two closed
sets glue when their intersection is preconnected.
-/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace Complex

/-- A path from `y` to `x` avoiding `K` supplies a continuous logarithm of
`z ↦ (z - x) / (z - y)` on `K`, without local connectedness assumptions on `K`. -/
theorem exists_log_div_of_joinedIn {K : Set ℂ} {x y : ℂ} (h : JoinedIn Kᶜ y x) :
    ∃ f : C(K, ℂ), ∀ z : K, exp (f z) = (z.val - x) / (z.val - y) := by
  let γ := h.somePath
  have hnum (t : I) (z : K) : z.val - γ t ≠ 0 := by
    intro he
    exact h.somePath_mem t (sub_eq_zero.mp he ▸ z.property)
  have hden (z : K) : z.val - y ≠ 0 := by
    intro he
    exact h.source_mem (sub_eq_zero.mp he ▸ z.property)
  let H : C(I × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun tz ↦ ⟨(tz.2.val - γ tz.1) / (tz.2.val - y),
      div_ne_zero (hnum tz.1 tz.2) (hden tz.2)⟩,
      by
        apply Continuous.subtype_mk
        exact ((continuous_subtypeVal.comp continuous_snd).sub
          (γ.continuous.comp continuous_fst)).div
          ((continuous_subtypeVal.comp continuous_snd).sub continuous_const)
          (fun tz ↦ hden tz.2)⟩
  let f₀ : C(K, ℂ) := .const _ 0
  have H₀ (z : K) : H (0, z) = ⟨exp (f₀ z), exp_ne_zero _⟩ := by
    apply Subtype.ext
    simp [H, γ, f₀, div_self (hden z)]
  let F := isCoveringMap_exp.liftHomotopy H f₀ H₀
  refine ⟨⟨fun z ↦ F (1, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z ↦ ?_⟩
  have he := congrArg Subtype.val
    (congr_fun (isCoveringMap_exp.liftHomotopy_lifts H f₀ H₀) (1, z))
  simpa [F, H, γ] using he

/-- Two continuous logarithms on a preconnected space differ by a constant whose
exponential is one. This also includes the empty space. -/
theorem exists_const_add_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, exp (f z) = exp (g z)) :
    ∃ c : ℂ, exp c = 1 ∧ ∀ z, f z = g z + c := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, exp_zero, fun z ↦ isEmptyElim z⟩
  | inr h =>
    obtain ⟨p⟩ := h
    let c := f p - g p
    have hc : exp c = 1 := exp_eq_exp_iff_exp_sub_eq_one.mp (he p)
    refine ⟨c, hc, ?_⟩
    have hfg := isCoveringMap_exp.eq_of_comp_eq hf (hg.add continuous_const)
      (g₂ := fun z ↦ g z + c) ?_ p (by dsimp [c]; ring)
    · exact fun z ↦ congr_fun hfg z
    · funext z
      apply Subtype.ext
      simp only [Function.comp_apply, exp_add, hc, mul_one]
      exact he z

/-- Continuous logarithms on two closed sets glue if their intersection is preconnected.
No connectedness or local connectedness of the two sets is required. -/
theorem exists_log_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B))
    {g : X → ℂ} (fA : C(A, ℂ)) (fB : C(B, ℂ))
    (heA : ∀ z : A, exp (fA z) = g z.val)
    (heB : ∀ z : B, exp (fB z) = g z.val) :
    ∃ f : C(↥(A ∪ B), ℂ), ∀ z, exp (f z) = g z.val := by
  classical
  let a : ↥(A ∩ B) → A := fun z ↦ ⟨z.val, z.property.1⟩
  let b : ↥(A ∩ B) → B := fun z ↦ ⟨z.val, z.property.2⟩
  let := Subtype.preconnectedSpace hAB
  obtain ⟨c, hc, hab⟩ := exists_const_add_of_exp_eq
    (fA.continuous.comp (show Continuous a by fun_prop))
    (fB.continuous.comp (show Continuous b by fun_prop))
    (fun z ↦ (heA (a z)).trans (heB (b z)).symm)
  let f : ↥(A ∪ B) → ℂ := fun z ↦
    if hz : z.val ∈ A then fA ⟨z.val, hz⟩ else fB ⟨z.val, z.property.resolve_left hz⟩ + c
  have hfA (z : ↥(A ∪ B)) (hz : z.val ∈ A) : f z = fA ⟨z.val, hz⟩ := by
    simp [f, hz]
  have hfB (z : ↥(A ∪ B)) (hz : z.val ∈ B) : f z = fB ⟨z.val, hz⟩ + c := by
    by_cases ha : z.val ∈ A
    · simpa [f, ha, a, b] using hab ⟨z.val, ha, hz⟩
    · simp [f, ha]
  have hcontA : ContinuousOn f {z | z.val ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (fun z : {z : ↥(A ∪ B) | z.val ∈ A} ↦ f z.val) =
        (fun z ↦ fA ⟨z.val.val, z.property⟩) := funext fun z ↦ hfA z.val z.property
    rw [show {z : ↥(A ∪ B) | z.val ∈ A}.domRestrict f = _ from heq]
    exact fA.continuous.comp (by fun_prop)
  have hcontB : ContinuousOn f {z | z.val ∈ B} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (fun z : {z : ↥(A ∪ B) | z.val ∈ B} ↦ f z.val) =
        (fun z ↦ fB ⟨z.val.val, z.property⟩ + c) := funext fun z ↦ hfB z.val z.property
    rw [show {z : ↥(A ∪ B) | z.val ∈ B}.domRestrict f = _ from heq]
    exact (fB.continuous.comp (by fun_prop)).add continuous_const
  have hcover : {z : ↥(A ∪ B) | z.val ∈ A} ∪ {z | z.val ∈ B} = univ := by
    ext z
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact z.property
  have hcont := hcontA.union_of_isClosed hcontB
    (hA.preimage continuous_subtypeVal) (hB.preimage continuous_subtypeVal)
  rw [hcover, continuousOn_univ] at hcont
  refine ⟨⟨f, hcont⟩, fun z ↦ ?_⟩
  rcases z.property with hz | hz
  · change exp (f z) = _
    rw [hfA z hz, heA]
  · change exp (f z) = _
    rw [hfB z hz, exp_add, hc, mul_one, heB]

end Complex
