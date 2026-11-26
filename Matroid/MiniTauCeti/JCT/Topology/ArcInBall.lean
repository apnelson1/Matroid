module

public import Matroid.MiniTauCeti.JCT.Topology.ArcComplement
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Nonseparation inside a planar ball

A compact arc wholly contained in a ball does not separate that ball.
-/

@[expose] public section

open Set Topology Metric Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {A : Set E} {c a b : E} {r : ℝ}

/-- A planar arc contained in an open ball has path-connected complement in that ball. -/
theorem IsArc.isPathConnected_ball_sdiff (hA : IsArc A) (hAr : A ⊆ ball c r) :
    IsPathConnected (ball c r \ A) := by
  have hr : 0 < r := by
    obtain ⟨x, hx⟩ := hA.isPathConnected.nonempty
    exact nonempty_ball.mp ⟨x, hAr hx⟩
  let e := OpenPartialHomeomorph.univBall (E := E) c r
  have heS : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have heT : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have ht {z : E} (hz : z ∈ ball c r) : z ∈ e.symm.source := by
    change z ∈ e.target
    rwa [heT]
  obtain ⟨f, hf, hfA⟩ := hA
  let g : C(unitInterval, E) := ⟨e.symm ∘ f,
    (e.symm.continuousOn.mono (heT.symm ▸ hAr)).comp_continuous f.continuous
      (fun t ↦ hfA ▸ mem_range_self t)⟩
  have hg : Injective g := by
    intro s t h
    apply hf
    exact e.symm.injOn (ht (hAr (hfA ▸ mem_range_self s)))
      (ht (hAr (hfA ▸ mem_range_self t))) h
  have hB : IsArc (e.symm '' A) :=
    ⟨g, hg, by change range (e.symm ∘ f) = _; rw [range_comp, hfA]⟩
  have he : Continuous e := OpenPartialHomeomorph.continuous_univBall c r
  convert hB.isPathConnected_compl.image he using 1
  ext z
  constructor
  · rintro ⟨hzball, hzA⟩
    refine ⟨e.symm z, ?_, e.right_inv (heT.symm ▸ hzball)⟩
    rintro ⟨w, hw, heq⟩
    exact hzA (e.symm.injOn (ht (hAr hw)) (ht hzball) heq ▸ hw)
  · rintro ⟨w, hw, rfl⟩
    have hwS : w ∈ e.source := heS.symm ▸ mem_univ w
    refine ⟨heT ▸ e.map_source hwS, ?_⟩
    intro hwA
    exact hw ⟨e w, hwA, e.left_inv hwS⟩

/-- A primitive link with distinct endpoints cannot separate a ball containing it. -/
theorem IsPrimitiveLink.isPathConnected_ball_sdiff (hA : IsPrimitiveLink A a b)
    (hab : a ≠ b) (hAr : A ⊆ ball c r) : IsPathConnected (ball c r \ A) :=
  (hA.isArc hab).isPathConnected_ball_sdiff hAr
