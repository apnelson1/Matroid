module

public import Mathlib.Topology.Closure

@[expose] public section

open Set

variable {X : Type*} [TopologicalSpace X]

theorem IsOpen.interior_closure_eq_iff_frontier_subset {U : Set X} (hU : IsOpen U) :
    interior (closure U) = U ↔ frontier U ⊆ closure (interior Uᶜ) := by
  rw [interior_compl, closure_compl]
  refine ⟨fun he ↦ ?_, fun hf ↦ hU.subset_interior_closure.antisymm' fun x hx ↦ ?_⟩
  · rw [he]
    exact fun _ hx ↦ (disjoint_frontier_iff_isOpen.mpr hU).notMem_of_mem_left hx
  by_contra hn
  exact hf ⟨interior_subset hx, fun hi ↦ hn (interior_subset hi)⟩ hx

theorem IsOpen.interior_closure_eq_of_frontier_subset_closure {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint U V) (hf : frontier U ⊆ closure V) :
    interior (closure U) = U :=
  (hU.interior_closure_eq_iff_frontier_subset).mpr (hf.trans (closure_mono
    (interior_maximal (fun _ hx hu ↦ hd.notMem_of_mem_right hx hu) hV)))
