module

public import Matroid.MiniTauCeti.JCT.Geometry.Polygon.PolygonalPath
public import Matroid.MiniTauCeti.JCT.Topology.Circuit.Parametrization

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace PolygonalPath

variable {x : E} {P : PolygonalPath x x}

theorem IsSimpleLoop.isCircuit (h : P.IsSimpleLoop) : IsCircuit P.toSet :=
  P.toSet_eq_range_toPath ▸ Path.IsSimpleLoop.isCircuit h

end PolygonalPath

namespace Polygon

variable {n : ℕ} {p : Polygon E n}

theorem IsSimple.isCircuit (h : p.IsSimple ℝ) : IsCircuit (p.boundary ℝ) := by
  let := h.neZero
  exact toSet_toPolygonalPath p 0 ▸ ((isSimple_iff_isSimpleLoop p 0).mp h).isCircuit

end Polygon
