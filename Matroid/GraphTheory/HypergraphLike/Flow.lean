module

public import Matroid.GraphTheory.HypergraphLike.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace HypergraphLike

variable {V I E Gr Gr' M : Type*} [AddCommMonoid M] {G : Gr} [HypergraphLike V I E G] {H : Gr'}
    [HypergraphLike V I E H] {S : Set V} {F : Set E}

open Set Function BigOperators

structure IsFlow (G : Gr) [HypergraphLike V I E G] [HypergraphLike.LocallyFinite G]
    (f : I → M) (b : V → M) where
  edge_conservation (e : E) :
    let : Fintype ↑(edgeFiber G e) := Fintype.ofFinite ↑(edgeFiber G e)
    ∑ i ∈ (edgeFiber G e).toFinset, f i = 0
  vertex_conservation (v : V) :
    let : Fintype ↑(vertexFiber G v) := Fintype.ofFinite ↑(vertexFiber G v)
    ∑ i ∈ vertexFiber G v, f i = b v



end HypergraphLike
