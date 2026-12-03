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

variable {G : Gr} [HypergraphLike V I E G] {be : E → M}

structure Flow (G : Gr) [HypergraphLike V I E G] (be : E → M := 0) where
  flow' : I(G) → M
  edge_conservation' (e : E) : ∑ᶠ (i) (_ : i.val ∈ edgeFiber G e), flow' i = be e

noncomputable def Flow.flow (f : Flow G be) : I → M :=
  let : DecidablePred (· ∈ I(G)) := Classical.decPred _
  fun i ↦ if hi : i ∈ I(G) then f.flow' ⟨i, hi⟩ else 0

lemma Flow.edge_conservation (f : Flow G be) (e : E) :
    ∑ᶠ (i) (hi : i ∈ edgeFiber G e), f.flow i = be e := by
  rw [← f.edge_conservation' e]
  sorry

noncomputable def Flow.demand (f : Flow G be) (v : V) : M :=
  ∑ᶠ (i) (_ : i.val ∈ vertexFiber G v), f.flow' i

def Flow.isWithin (f : Flow G be) (s : I → Set M)  : Prop :=
  ∀ i, f.flow' i ∈ s i.val

structure NZFlow (G : Gr) [HypergraphLike V I E G] (be : E → M := 0) extends Flow G be where
  nowhere_zero' (i : I(G)) : flow' i ≠ 0

lemma NZFlow.nowhere_zero (f : NZFlow G be) {i : I} (hi : i ∈ I(G)) : f.flow i ≠ 0 := by
  simp [Flow.flow, hi, f.nowhere_zero']

structure OrderedFlow [LE M] (G : Gr) [HypergraphLike V I E G] (be : E → M := 0) extends
    Flow G be where
  source_nonpos' (i) : IsSource G i.val → ¬ IsTarget G i.val → flow' i ≤ 0
  target_nonneg' (i) : IsTarget G i.val → ¬ IsSource G i.val → 0 ≤ flow' i

lemma OrderedFlow.source_nonpos [LE M] (f : OrderedFlow G be) {i : I} (his : IsSource G i)
    (hit : ¬ IsTarget G i) : f.flow i ≤ 0 := by
  simp only [Flow.flow, his.mem_incs, ↓reduceDIte]
  exact f.source_nonpos' ⟨i, his.mem_incs⟩ his hit

lemma OrderedFlow.target_nonneg [LE M] (f : OrderedFlow G be) {i : I} (hit : IsTarget G i)
    (his : ¬ IsSource G i) : 0 ≤ f.flow i := by
  simp only [Flow.flow, hit.mem_incs, ↓reduceDIte]
  exact f.target_nonneg' ⟨i, hit.mem_incs⟩ hit his

structure KFlow (G : Gr) [HypergraphLike V I E G] (k : ℕ) (be : E → ℤ := 0) extends
    NZFlow G be, OrderedFlow G be where
  bounded' (i) : Int.natAbs (flow' i) < k

lemma KFlow.bounded {k : ℕ} {be : E → ℤ} (f : KFlow G k be) {i : I} (hi : i ∈ I(G)) :
    (f.flow i).natAbs < k := by
  simp only [Flow.flow, hi, ↓reduceDIte, f.bounded']

/-- For empty hypergraphs, the flow number is 0 and is the only hypergraph to have flow number 0. -/
noncomputable def FlowNumber (G : Gr) [HypergraphLike V I E G] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ f : KFlow G n, f.demand = 0), (n : ℕ∞)

scoped notation "ε(" G ")" => HypergraphLike.FlowNumber G

end Definitions
end HypergraphLike
