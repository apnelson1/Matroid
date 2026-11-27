module

public import Matroid.GraphTheory.GraphTopology.Defs
public import Matroid.MiniTauCeti.JCT.Geometry.SegmentFigure.Basic

import Matroid.GraphTheory.GraphTopology.Basic

@[expose] public section

open Set

namespace GraphLike

variable {X : Type*} [TopologicalSpace X]

variable [AddCommGroup X] [Module ℝ X] {G : GraphLike X}

def IsPolygonal (G : GraphLike X) : Prop :=
  ∀ {e : Set X}, e ∈ E(G) → IsSegmentFigure e

theorem IsPolygonal.isSegmentFigure_carrier (hG : G.IsPolygonal) [G.Finite] :
    IsSegmentFigure G.carrier := by
  rw [G.carrier_eq_vertexSet_union_sUnion_edges, sUnion_eq_biUnion]
  exact (IsSegmentFigure.of_finite Finite.vertexSet_finite).union
    (IsSegmentFigure.biUnion Finite.edgeSet_finite fun _ he ↦ hG he)

end GraphLike
