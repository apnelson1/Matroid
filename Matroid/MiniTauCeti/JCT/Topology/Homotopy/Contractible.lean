module

public import Mathlib.Topology.Homotopy.Contractible

public section

theorem ContractibleSpace.of_homotopy_retract {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace X]
    (i : C(Y, X)) (r : C(X, Y)) (hri : (r.comp i).Homotopic (ContinuousMap.id Y)) :
    ContractibleSpace Y := by
  obtain ⟨y, hy⟩ : (r.comp i).Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using
      ((id_nullhomotopic X).comp_right r).comp_left i
  exact (contractible_iff_id_nullhomotopic Y).mpr ⟨y, hri.symm.trans hy⟩
