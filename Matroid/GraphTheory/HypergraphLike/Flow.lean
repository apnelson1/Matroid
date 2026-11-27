module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ENat.Defs
public import Matroid.GraphTheory.HypergraphLike.Finite

import Mathlib.Data.ENat.Lattice

public section

namespace HypergraphLike

variable {V I E Gr Gr' M : Type*} [AddCommMonoid M] {S : Set V} {F : Set E}

open Set Function BigOperators

section Definitions

variable (G : Gr) [HypergraphLike V I E G] [HypergraphLike.LocallyFinite G] (f : I → M)

structure IsFlow (b : V → M) where
  edge_conservation (e : E) : ∑ᶠ i ∈ edgeFiber G e, f i = 0
  vertex_conservation (v : V) : ∑ᶠ i ∈ vertexFiber G v, f i = b v

structure IsNZFlow (b : V → M := 0) extends IsFlow G f b where
  nowhere_zero : ∀ i ∈ I(G), f i ≠ 0

structure IsIntFlow (f : I → ℤ) (k : ℕ) (b : V → ℤ := 0) extends IsNZFlow G f b where
  bounded : ∀ i ∈ I(G), Int.natAbs (f i) < k
  source_nonpos : ∀ i, IsSource G i → ¬ IsTarget G i → f i ≤ 0
  target_nonneg : ∀ i, IsTarget G i → ¬ IsSource G i → 0 ≤ f i

/-- For empty hypergraphs, the flow number is 0 and is the only hypergraph to have flow number 0. -/
noncomputable def FlowNumber (G : Gr) [HypergraphLike V I E G] [HypergraphLike.LocallyFinite G] :
    ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ f : I → ℤ, IsIntFlow G f n), (n : ℕ∞)

scoped notation "ε(" G ")" => HypergraphLike.FlowNumber G

end Definitions
end HypergraphLike
