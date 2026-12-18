module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Finset.SDiff
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

open scoped symmDiff

variable {α ι β : Type*}

@[simp]
theorem zmodTwo_indicator (a : ZMod 2) : (if a = 0 then 0 else 1) = a := by
  decide +revert

theorem Function.support_add_zmodTwo (f g : α → ZMod 2) :
    Function.support (f + g) = Function.support f ∆ Function.support g := by
  ext a
  simp only [Function.mem_support, Pi.add_apply, Set.mem_symmDiff]
  generalize f a = u, g a = v
  decide +revert

noncomputable def Function.zmodTwoEquivSet : (α → ZMod 2) ≃ Set α where
  toFun := Function.support
  invFun s := s.indicator 1
  left_inv f := by
    classical
    funext a
    simp [Set.indicator_apply, mem_support]
  right_inv s := by
    ext a
    simp

noncomputable def Function.zmodTwoAddEquivSet : (α → ZMod 2) ≃+ AsBoolRing (Set α) where
  toEquiv := Function.zmodTwoEquivSet.trans toBoolRing
  map_add' f g := ofBoolRing.injective <| Function.support_add_zmodTwo f g

namespace Finsupp

def zmodTwoEquivFinsupp [DecidableEq α] : (α →₀ ZMod 2) ≃ (Finset α) where
  toFun f := f.support
  invFun s := ⟨s, fun a ↦ if a ∈ s then 1 else 0, by simp⟩
  right_inv _ := rfl
  left_inv f := by
    ext a
    simp

@[simp, grind =]
lemma zmodTwoEquivFinsupp_apply [DecidableEq α] (f : α →₀ ZMod 2) :
    zmodTwoEquivFinsupp f = f.support := rfl

@[simp, grind =]
lemma zmodTwoEquivFinsupp_symm_apply [DecidableEq α] (s : Finset α) :
    zmodTwoEquivFinsupp.symm s = ⟨s, fun a ↦ if a ∈ s then 1 else 0, by simp⟩ := rfl

theorem support_add_zmodTwo (x y : α →₀ ZMod 2) :
    ((x + y).support : Set α) = (x.support : Set α) ∆ (y.support : Set α) := by
  rw [← fun_support_eq, FunLike.coe_add, Function.support_add_zmodTwo, fun_support_eq,
    fun_support_eq]

def zmodTwoAddEquivFinset [DecidableEq α] : (α →₀ ZMod 2) ≃+ AsBoolRing (Finset α) where
  toEquiv := zmodTwoEquivFinsupp
  map_add' f g := by
    change (f + g).support = f.support ∆ g.support
    exact Finset.coe_injective (by simpa using support_add_zmodTwo f g)

@[simp, grind =]
lemma zmodTwoAddEquivFinset_apply [DecidableEq α] (f : α →₀ ZMod 2) :
    zmodTwoAddEquivFinset f = f.support := rfl

-- @[simp, grind =]
-- lemma zmodTwoAddEquivFinset_symm_apply [DecidableEq α] (s : Finset α) :
--     zmodTwoAddEquivFinset.symm s = ⟨s, fun a ↦ if a ∈ s then 1 else 0, by simp⟩ := rfl

lemma support_sum_eq_finsetSum [DecidableEq α] (s : Finset ι) (f : ι → α →₀ ZMod 2) :
    (∑ i ∈ s, f i).support = ∑ i ∈ s, toBoolRing (f i).support :=
  map_sum zmodTwoAddEquivFinset f s

@[simp, grind →]
lemma eq_one_of_mem_support_zmodTwo {f : α →₀ ZMod 2} {a : α} (h : a ∈ f.support) :
    f a = 1 := by
  rw [mem_support_iff] at h
  generalize f a = u at h
  decide +revert

lemma sum_eq_linearCombination (c : α →₀ ZMod 2) {β : Type*} [AddCommMonoid β] [Module (ZMod 2) β]
    (f : α → β) : ∑ e ∈ c.support, f e = c.linearCombination _ f := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h : c e = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (mem_support_iff.mp he)
  simp [h, one_smul]

end Finsupp
