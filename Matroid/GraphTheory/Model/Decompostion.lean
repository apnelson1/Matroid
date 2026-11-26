module

public import Matroid.GraphTheory.Model.Defs
public import Matroid.GraphTheory.HypergraphLike.Compatibility
public import Matroid.GraphTheory.HypergraphLike.Connected

open Set Function HypergraphLike

namespace Model

variable {V I E : Type*} {G H : GraphModel (GraphModel V I E) (GraphModel V I E) (GraphModel V I E)}

notation "G2(" V "," I "," E ")" =>
  GraphModel (GraphModel V I E) (GraphModel V I E) (GraphModel V I E)

notation "O(" G ")" => (V(G) ∪ E(G) ∪ I(G))

def IsFlag (G : GraphModel V I E) : Prop :=
  MinimalWith (IsSubgraph · ·) (fun H ↦ Nonempty I(H)) G

structure IsDecomposition (G : G2(V, I, E)) : Prop where
  inc_isFlag (i) (hi : i ∈ I(G)) : IsFlag i
  vert_connected (v) (hv : v ∈ V(G)) : HypergraphLike.Connected v
  edge_connected (e) (he : e ∈ E(G)) : HypergraphLike.Connected e
  disjoint_sets : PairwiseDisjoint {V(G), E(G), I(G)} id
  pairwise_compat : O(G).Pairwise (Compatible · ·)

structure IsDisjointDecomposition (G : G2(V, I, E)) : Prop extends IsDecomposition G where
  pairwise_disjoint : PairwiseDisjoint O(G) id

-- structure IsInterDecomposition (G : G2(V, I, E)) : Prop extends IsDecomposition G where
--   edge_inter (e) (he : e ∈ E(G)) : e = ⋂₀ (incVerts G e)


end Model
