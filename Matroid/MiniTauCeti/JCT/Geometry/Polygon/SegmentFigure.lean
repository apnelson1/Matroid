module

public import Matroid.MiniTauCeti.JCT.Geometry.Polygon.Basic
public import Matroid.MiniTauCeti.JCT.Geometry.SegmentFigure.Basic

@[expose] public section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[grind .]
theorem Polygon.isSegmentFigure_boundary {n : ℕ} (p : Polygon V n) :
    IsSegmentFigure (p.boundary ℝ) := by
  rw [Polygon.boundary_eq_iUnion_segment]
  exact IsSegmentFigure.iUnion fun i ↦ isSegmentFigure_segment _ _

end
