module

public import Matroid.GraphTheory.GraphTopology.Restriction
public import Matroid.GraphTheory.GraphTopology.StraightLine

import Matroid.GraphTheory.GraphTopology.SegmentFigure

@[expose] public section

open Set Function
open scoped GraphLike

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] {G : GraphLike X}
  {A : Set X}

namespace GraphLike

theorem restrict_isStraightLine (hG : G.IsStraightLine) (A : Set X) :
    (G.restrict A).IsStraightLine := by
  intro e he x y h
  rw [G.restrict_edgeSet A] at he
  rw [G.restrict_edgeBoundary he.2] at h
  exact hG he.1 h

theorem IsStraightLine.isSegmentFigure_restrict (hG : G.IsStraightLine)
    (hV : (A ∩ V(G)).Finite) (hE : {e ∈ E(G) | e ⊆ A}.Finite) :
    IsSegmentFigure (G.restrict A : Set X) := by
  let : (G.restrict A).Finite := (G.restrict_finite_iff A).mpr ⟨hV, hE⟩
  exact (restrict_isStraightLine hG A).isSegmentFigure_carrier

theorem restrict_isPolygonal (hG : G.IsPolygonal) (A : Set X) : (G.restrict A).IsPolygonal := by
  intro e he
  rw [G.restrict_edgeSet A] at he
  exact hG he.1

end GraphLike

variable [ContinuousAdd X] [ContinuousSMul ℝ X]

theorem IsSegmentFigure.exists_common_straightLineGraphLike_restrictions {ι : Type*} [Finite ι]
    {S : ι → Set X} [T2Space ↥(⋃ i, S i)] (hS : ∀ i, IsSegmentFigure (S i)) (hA : A.Finite)
    (hAS : A ⊆ ⋃ i, S i) : ∃ G : GraphLike X, G.Finite ∧ G.IsStraightLine ∧ G.carrier = ⋃ i, S i ∧
      A ⊆ G.vertexSet ∧ ∀ i, (G.restrict (S i) : Set X) = S i := by
  obtain ⟨G, hfin, hstraight, hcarrier, hvertices, hcover⟩ :=
    IsSegmentFigure.exists_common_straightLineGraphLike hS hA hAS
  refine ⟨G, hfin, hstraight, hcarrier, hvertices, fun i ↦ ?_⟩
  simpa only [GraphLike.coe_restrict, sUnion_eq_biUnion] using (hcover i).symm
