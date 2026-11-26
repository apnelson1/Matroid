module

public import Matroid.ForMathlib.Data.Finsupp.ZModTwo
public import Matroid.Representation.CycleSpace
public import Mathlib.Tactic.Basify

@[expose] public section

open Set symmDiff

namespace Matroid

variable {α : Type*} {C E F I : Set α} {e : α} {K : Set (Set α)}
    (hΔ : ∀ ⦃F D⦄, F ∈ K → D ∈ K → F.Finite → D.Finite → F ∆ D ∈ K)

def symmDiffSubmodule (K : Set (Set α))
    (hΔ : ∀ ⦃F D⦄, F ∈ K → D ∈ K → F.Finite → D.Finite → F ∆ D ∈ K) :
    Submodule (ZMod 2) (α →₀ ZMod 2) where
  carrier := {c | c = 0 ∨ (c.support : Set α) ∈ K}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) hy
    · simpa using hy
    obtain rfl | hy := hy
    · simp [hx]
    exact Or.inr (Finsupp.support_add_zmodTwo x y ▸
      hΔ hx hy x.support.finite_toSet y.support.finite_toSet)
  smul_mem' := by
    intro r x hx
    obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) r
    · exact Or.inl (zero_smul _ _)
    simpa using hx

private lemma mkQ_linearCombination_eq_zero (Z : Submodule (ZMod 2) (α →₀ ZMod 2))
    (c : α →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) (Z.mkQ <| Finsupp.single · 1) c = 0 ↔ c ∈ Z := by
  change Finsupp.linearCombination (ZMod 2) (Z.mkQ ∘ (fun e ↦ Finsupp.single e 1)) c = 0 ↔ _
  rw [← Z.mkQ.map_finsupp_linearCombination]
  have hc : Finsupp.linearCombination (ZMod 2) (fun e ↦ Finsupp.single e 1) c = c := by
    ext a
    simp [Finsupp.linearCombination_apply]
  rw [hc]
  exact Submodule.Quotient.mk_eq_zero Z

noncomputable def ofSymmDiff (E : Set α) (K : Set (Set α))
    (hΔ : ∀ ⦃F D⦄, F ∈ K → D ∈ K → F.Finite → D.Finite → F ∆ D ∈ K) : Matroid α :=
  Matroid.ofFun (ZMod 2) E (fun e ↦ (symmDiffSubmodule K hΔ).mkQ (Finsupp.single e 1))

@[simp] lemma ofSymmDiff_E : (ofSymmDiff E K hΔ).E = E := rfl

instance : (ofSymmDiff E K hΔ).Finitary := inferInstanceAs (Matroid.ofFun (ZMod 2) E _).Finitary

noncomputable def ofSymmDiffRep (E : Set α) (K : Set (Set α))
    (hΔ : ∀ ⦃F D⦄, F ∈ K → D ∈ K → F.Finite → D.Finite → F ∆ D ∈ K) :
    (ofSymmDiff E K hΔ).Rep (ZMod 2) ((α →₀ ZMod 2) ⧸ symmDiffSubmodule K hΔ) :=
  Matroid.repOfFun (ZMod 2) E (fun e ↦ (symmDiffSubmodule K hΔ).mkQ (Finsupp.single e 1))

lemma ofSymmDiffRep_apply (he : e ∈ E) :
    ofSymmDiffRep E K hΔ e = (symmDiffSubmodule K hΔ).mkQ (Finsupp.single e 1) :=
  Matroid.repOfFun_apply (ZMod 2) he

lemma ofSymmDiffRep_sum_eq_zero_iff {c : α →₀ ZMod 2} (hc : (c.support : Set α) ⊆ E) :
    c.linearCombination (ZMod 2) (ofSymmDiffRep E K hΔ) = 0 ↔ c ∈ symmDiffSubmodule K hΔ := by
  rw [← mkQ_linearCombination_eq_zero]
  exact Eq.congr_left <| Finset.sum_congr rfl fun e he ↦
    congrArg (c e • ·) (ofSymmDiffRep_apply hΔ (hc he))

lemma ofSymmDiffRep_finsetSum_eq_zero_iff (hf : F.Finite) (hE : F ⊆ E) :
    ∑ e ∈ hf.toFinset, ofSymmDiffRep E K hΔ e = 0 ↔ F = ∅ ∨ F ∈ K := by
  let c : α →₀ ZMod 2 := Finsupp.indicator hf.toFinset (fun _ _ ↦ 1)
  have hs : c.support = hf.toFinset := by
    classical
    ext e
    simp [c]
  rw [← hs, c.sum_eq_linearCombination,
    ofSymmDiffRep_sum_eq_zero_iff hΔ (by grind [Finite.coe_toFinset])]
  change c = 0 ∨ (c.support : Set α) ∈ K ↔ F = ∅ ∨ F ∈ K
  simp [← Finsupp.support_eq_empty, hs]

lemma ofSymmDiffRep_sum_toFinset_eq_zero_iff_of_nonempty (hf : F.Finite) (hE : F ⊆ E)
    (hne : F.Nonempty) : ∑ e ∈ hf.toFinset, ofSymmDiffRep E K hΔ e = 0 ↔ F ∈ K := by
  rw [ofSymmDiffRep_finsetSum_eq_zero_iff hΔ hf hE]
  simp [hne]

lemma ofSymmDiffRep_cycleSpace_eq_inf :
    (ofSymmDiffRep E K hΔ).cycleSpace =
      symmDiffSubmodule K hΔ ⊓ Finsupp.supported (ZMod 2) (ZMod 2) E := by
  ext c
  rw [Matroid.Rep.mem_cycleSpace_iff, Finsupp.fun_support_eq, Submodule.mem_inf,
    Finsupp.mem_supported, ofSymmDiff_E, and_congr_left_iff]
  exact ofSymmDiffRep_sum_eq_zero_iff hΔ

lemma ofSymmDiff_isCircuit : (ofSymmDiff E K hΔ).IsCircuit C ↔
    C ⊆ E ∧ Minimal (fun F ↦ F ∈ K ∧ F.Nonempty) C ∧ C.Finite := by
  have support (F : Set α) :
      ((∃ c ∈ (ofSymmDiffRep E K hΔ).cycleSpace, (c.support : Set α) = F) ∧ F.Nonempty) ↔
        (F ∈ K ∧ F.Nonempty) ∧ F ⊆ E ∧ F.Finite := by
    rw [Rep.exists_mem_cycleSpace_support_eq_iff_binary, ofSymmDiff_E]
    suffices (hF : F.Finite) → F ⊆ E → F.Nonempty →
        (∑ e ∈ hF.toFinset, (ofSymmDiffRep E K hΔ) e = 0 ↔ F ∈ K) by
      grind
    exact ofSymmDiffRep_sum_toFinset_eq_zero_iff_of_nonempty hΔ
  simp_rw [(ofSymmDiffRep E K hΔ).isCircuit_iff_minimal_cycleSpace_support, support]
  constructor
  · rintro ⟨⟨hK, hCE, hf⟩, hmin⟩
    exact ⟨hCE, ⟨hK, fun F hF hFC ↦ hmin ⟨hF, hFC.trans hCE, hf.subset hFC⟩ hFC⟩, hf⟩
  rintro ⟨hCE, hmin, hf⟩
  exact hmin.and_right ⟨hCE, hf⟩

lemma ofSymmDiff_indep :
    (ofSymmDiff E K hΔ).Indep I ↔ I ⊆ E ∧ ∀ F ⊆ I, F ∈ K → F.Finite → F = ∅ := by
  rw [indep_iff_forall_subset_not_isCircuit', and_comm, ofSymmDiff_E]
  refine and_congr_right fun hIE ↦ ⟨fun hi F hFI hK hf ↦ ?_, fun hi C hCI hC ↦ ?_⟩
  · by_contra hne
    obtain ⟨D, hDF, hmin⟩ :=
      hf.exists_minimal_subset (P := fun D ↦ D ∈ K ∧ D.Nonempty) ⟨hK, ne_empty_iff_nonempty.mp hne⟩
    exact hi D (hDF.trans hFI) ((ofSymmDiff_isCircuit hΔ).mpr
      ⟨hDF.trans (hFI.trans hIE), hmin, hf.subset hDF⟩)
  obtain ⟨_, hmin, hf⟩ := (ofSymmDiff_isCircuit hΔ).mp hC
  exact hmin.prop.2.ne_empty (hi C hCI hmin.prop.1 hf)

lemma ofSymmDiffRep_cycleSpace (hE : ∀ ⦃F⦄, F ∈ K → F.Finite → F ⊆ E) :
    (ofSymmDiffRep E K hΔ).cycleSpace = symmDiffSubmodule K hΔ := by
  rw [ofSymmDiffRep_cycleSpace_eq_inf, inf_eq_left]
  intro c hc
  rw [Finsupp.mem_supported]
  obtain rfl | hK := hc
  · simp
  exact hE hK c.support.finite_toSet

lemma ofSymmDiff_representable : (ofSymmDiff E K hΔ).Representable (ZMod 2) :=
  (ofSymmDiffRep E K hΔ).representable

end Matroid
