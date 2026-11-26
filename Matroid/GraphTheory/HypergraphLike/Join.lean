module

public import Matroid.GraphTheory.HypergraphLike.Basic
public import Matroid.ForMathlib.Card

@[expose] public section

open Set symmDiff

namespace HypergraphLike

variable {V I E Gr : Type*} {G : Gr} [HypergraphLike V I E G] {S T : Set V} {F D : Set E}

structure IsTJoin (G : Gr) [HypergraphLike V I E G] (T : Set V) (F : Set E) : Prop where
  subset : F ⊆ E(G)
  finite (v) : (incsBetween G {v} F).Finite
  odd (v) : v ∈ T ↔ Odd (incsBetween G {v} F).ncard

lemma IsTJoin.symmDiff (hF : IsTJoin G S F) (hD : IsTJoin G T D) : IsTJoin G (S ∆ T) (F ∆ D) := by
  refine ⟨symmDiff_subset_union.trans (union_subset hF.subset hD.subset), fun v ↦ ?_, fun v ↦ ?_⟩
    <;> rw [incsBetween_symmDiff_right]
  · exact ((hF.finite v).union (hD.finite v)).subset symmDiff_subset_union
  rw [mem_symmDiff, Set.odd_ncard_symmDiff (hF.finite v) (hD.finite v), hF.odd v, hD.odd v]

lemma IsTJoin.empty_symmDiff (hF : IsTJoin G ∅ F) (hD : IsTJoin G ∅ D) : IsTJoin G ∅ (F ∆ D) := by
  simpa using hF.symmDiff hD

end HypergraphLike
