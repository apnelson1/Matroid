module

public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Matrix Submodule Set LinearMap BigOperators

variable {R m n : Type*}

section Semiring

variable [Semiring R]

theorem vecMul_eq_sum [Fintype m] (M : Matrix m n R) (x : m → R) :
    x ᵥ* M = ∑ i, x i • M i := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl

@[deprecated Matrix.vecMul_injective_iff +typeChanged (since := "2026-11-24")]
theorem Matrix.vecMulLinear_injective_iff {R : Type*} [CommRing R] [Fintype m] {M : Matrix m n R} :
    Function.Injective M.vecMulLinear ↔ LinearIndependent R (fun i ↦ M i) :=
  Matrix.vecMul_injective_iff

end Semiring

section CommRing

variable [CommRing R] {M : Matrix m n R}

theorem mulVec_eq_sum [Fintype n] (M : Matrix m n R) (x : n → R) :
    M *ᵥ x = ∑ i, (x i) • (M · i) := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

@[deprecated Matrix.mulVec_injective_iff +typeChanged (since := "2026-11-24")]
theorem Matrix.mulVecLin_injective_iff [Fintype n] :
    Function.Injective M.mulVecLin ↔ LinearIndependent R (fun i ↦ Mᵀ i) :=
  mulVec_injective_iff

end CommRing
