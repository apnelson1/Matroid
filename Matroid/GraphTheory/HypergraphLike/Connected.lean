module

public import Matroid.ForMathlib.Order.Minimal
public import Matroid.GraphTheory.HypergraphLike.Subgraph
public import Matroid.GraphTheory.HypergraphLike.Compatibility
public import Matroid.GraphTheory.Model.Defs

open Set Function HypergraphLike

public section

namespace HypergraphLike

variable {V I E Gr Gr' : Type*} {G : Gr} [HypergraphLike V I E G] {H : Gr'} [HypergraphLike V I E H]
    {S : Set V} {F : Set E}

structure IsClosedSubgraph (G : Gr) [HypergraphLike V I E G] (H : Gr') [HypergraphLike V I E H] :
    Prop extends IsSubgraph G H where
  isVertClosed {v} : v ∈ V(G) → vertexFiber H v ⊆ I(G)
  isEdgeClosed {e} : e ∈ E(G) → edgeFiber H e ⊆ I(G)

def _root_.GraphModel.IsCompOf (G : GraphModel V I E) (H : Gr) [HypergraphLike V I E H] :=
  MinimalWith (IsClosedSubgraph · ·) (fun G ↦ G ≠ ⊥ ∧ IsClosedSubgraph G H) G

def IsCompOf (G : Gr) [HypergraphLike V I E G] (H : Gr') [HypergraphLike V I E H] :=
  (toModel G).IsCompOf H

/-- Weakly connectedness for digraphs -/
def Connected (G : Gr) [HypergraphLike V I E G] := IsCompOf G G


end HypergraphLike
