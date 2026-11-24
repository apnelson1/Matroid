/-
Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Connected components of the complement of a hyperplane

The complement of a level set of a surjective continuous real linear functional has two
connected components and two path components.
-/

public section

assert_not_exists Subgroup.index Nat.divisors
-- TODO assert_not_exists Cardinal

open Set Function Metric Topology
open scoped Convex ENNReal

-- Topology/Connected/PathConnected.lean --
variable {ι X : Type*} [TopologicalSpace X] in
open ConnectedComponents in
/-- A pairwise disjoint clopen cover by path-connected sets partitions the path components.
  Analogous to `ConnectedComponents.equivOfIsClopenOfIsConnected`. -/
noncomputable def ZerothHomotopy.equivOfIsClopenOfIsPathConnected {U : ι → Set X}
    (hclopen : ∀ i, IsClopen (U i))
    (hdisj : Pairwise (Disjoint on U)) (hunion : ⋃ i, U i = univ)
    (hpath : ∀ i, IsPathConnected (U i)) : ZerothHomotopy X ≃ ι := by
  let e : ConnectedComponents X ≃ ι := equivOfIsClopenOfIsConnected hclopen hdisj hunion
    fun i ↦ (hpath i).isConnected
  refine ⟨fun x ↦ e x.toConnectedComponents, fun i ↦ mk (hpath i).nonempty.some, fun x ↦ ?_,
    fun i ↦ equivOfIsClopenOfIsConnected_mk hclopen hdisj hunion
    (hpath · |>.isConnected) _ (hpath i).nonempty.some_mem⟩
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hunion x
  have he := equivOfIsClopenOfIsConnected_mk hclopen hdisj hunion (hpath · |>.isConnected) x hi
  exact Quotient.sound <| he ▸ (hpath i).joinedIn _ (hpath i).nonempty.some_mem _ hi |>.joined

section CodimensionOne

namespace ContinuousLinearMap

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (f : F →L[ℝ] ℝ) (c : ℝ)

private def boolConnectedComponents : Bool → Set ↥({x : F | f x = c}ᶜ)
| true => {x | c < f x.val}
| false => {x | f x.val < c}

private lemma boolConnectedComponents_compl (i : Bool) :
    (boolConnectedComponents f c i)ᶜ = boolConnectedComponents f c !i := by
  ext x
  simp only [boolConnectedComponents, mem_compl_iff]
  grind

private lemma boolConnectedComponents_clopen (i : Bool) :
    IsClopen (boolConnectedComponents f c i) := by
  have hopen : ∀ i, IsOpen (boolConnectedComponents f c i) := by
    intro i
    fin_cases i
    · exact isOpen_Ioi.preimage (f.continuous.comp continuous_subtypeVal)
    · exact isOpen_Iio.preimage (f.continuous.comp continuous_subtypeVal)
  have := (hopen !i).isClosed_compl
  rw [boolConnectedComponents_compl, Bool.not_not] at this
  exact ⟨this, hopen i⟩

private lemma boolConnectedComponents_disjoint :
    Pairwise (Disjoint on f.boolConnectedComponents c) := by
  intro i j _
  fin_cases i <;> fin_cases j <;> (try contradiction) <;> simp +contextual [
    disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem, boolConnectedComponents, le_of_lt]

private lemma boolConnectedComponents_iUnion : ⋃ i, f.boolConnectedComponents c i = univ := by
  ext x
  grind [boolConnectedComponents, mem_iUnion, Bool.exists_bool]

variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f}

private lemma boolConnectedComponents_pathConnected (hf : Surjective f) (i : Bool) :
    IsPathConnected (f.boolConnectedComponents c i) := by
  fin_cases i
  · have : PathConnectedSpace {x : F | c < f x} := isPathConnected_iff_pathConnectedSpace.mp <| by
      obtain ⟨x, hx⟩ := hf (c + 1)
      exact (convex_halfSpace_gt f.isLinear c).isPathConnected ⟨x, by simp [hx]⟩
    have hAs : {x : F | c < f x} ⊆ {x : F | f x = c}ᶜ := fun x hx => ne_of_gt hx
    have hU0 : boolConnectedComponents f c true = Set.range (Set.inclusion hAs) :=
      (range_inclusion hAs).symm
    exact hU0 ▸ isPathConnected_range (continuous_inclusion hAs)
  · have : PathConnectedSpace {x : F | f x < c} := isPathConnected_iff_pathConnectedSpace.mp <| by
      obtain ⟨x, hx⟩ := hf (c - 1)
      exact (convex_halfSpace_lt f.isLinear c).isPathConnected ⟨x, by simp [hx]⟩
    have hBs : {x : F | f x < c} ⊆ {x : F | f x = c}ᶜ := fun x hx => ne_of_lt hx
    have hU1 : boolConnectedComponents f c false = Set.range (Set.inclusion hBs) :=
      (Set.range_inclusion hBs).symm
    exact hU1 ▸ isPathConnected_range (continuous_inclusion hBs)

theorem connectedComponents_compl_hyperplane_card_eq_two (hf : Surjective f) :
    Nat.card (ConnectedComponents ↥({x : F | f x = c}ᶜ)) = 2 :=
  (Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected
    (boolConnectedComponents_clopen f c) (boolConnectedComponents_disjoint f c)
    (boolConnectedComponents_iUnion f c)
    fun i ↦ (boolConnectedComponents_pathConnected c hf i).isConnected)).trans <| by simp

theorem zerothHomotopy_compl_hyperplane_card_eq_two (hf : Surjective f) :
    Nat.card (ZerothHomotopy ↥({x : F | f x = c}ᶜ)) = 2 :=
  (Nat.card_congr (ZerothHomotopy.equivOfIsClopenOfIsPathConnected
    (boolConnectedComponents_clopen f c) (boolConnectedComponents_disjoint f c)
    (boolConnectedComponents_iUnion f c) (boolConnectedComponents_pathConnected c hf))).trans
    <| by simp

end ContinuousLinearMap
end CodimensionOne
