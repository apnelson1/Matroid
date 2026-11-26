module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Zorn

@[expose] public section

namespace Set

variable {α : Type*} {𝓕 : Set (Set α)} (hdiff : ∀ ⦃A B⦄, A ∈ 𝓕 → B ∈ 𝓕 → B ⊆ A → A \ B ∈ 𝓕)
  (hchain : ∀ ⦃C⦄, C ⊆ 𝓕 → IsChain (· ⊆ ·) C → C.Nonempty → ⋂₀ C ∈ 𝓕) {F : Set α} {x : α}

include hdiff hchain

lemma exists_minimal_nonempty_subset_mem (hF : F ∈ 𝓕) (hx : x ∈ F) :
    ∃ B ⊆ F, Minimal (fun A ↦ A ∈ 𝓕 ∧ A.Nonempty) B ∧ x ∈ B := by
  have lower (C : Set (Set α)) (hs : C ⊆ {A | A ∈ 𝓕 ∧ x ∈ A}) (hc : IsChain (· ⊆ ·) C)
      (hne : C.Nonempty) : ∃ B ∈ {A | A ∈ 𝓕 ∧ x ∈ A}, ∀ A ∈ C, B ⊆ A :=
    ⟨⋂₀ C, ⟨hchain (fun _ h ↦ (hs h).1) hc hne, fun _ h ↦ (hs h).2⟩, fun _ ↦ sInter_subset_of_mem⟩
  obtain ⟨B, hBF, hB⟩ := zorn_superset_nonempty _ lower F ⟨hF, hx⟩
  refine ⟨B, hBF, ⟨⟨hB.prop.1, ⟨x, hB.prop.2⟩⟩, fun A ⟨hA, a, ha⟩ hAB ↦ ?_⟩, hB.prop.2⟩
  by_cases hxA : x ∈ A
  · exact hB.2 ⟨hA, hxA⟩ hAB
  have hsub := hB.2 ⟨hdiff hB.prop.1 hA hAB, hB.prop.2, hxA⟩ sdiff_subset
  exact ((hsub (hAB ha)).right ha).elim

lemma exists_pairwiseDisjoint_sUnion_eq (hF : F ∈ 𝓕) : ∃ C : Set (Set α), C.PairwiseDisjoint id ∧
    ⋃₀ C = F ∧ ∀ B ∈ C, Minimal (fun A ↦ A ∈ 𝓕 ∧ A.Nonempty) B := by
  let P (C : Set (Set α)) := C.PairwiseDisjoint id ∧
    (∀ B ∈ C, Minimal (fun A ↦ A ∈ 𝓕 ∧ A.Nonempty) B) ∧ ⋃₀ C ⊆ F ∧ F \ ⋃₀ C ∈ 𝓕
  have upper (D : Set (Set (Set α))) (hs : D ⊆ {C | P C}) (hc : IsChain (· ⊆ ·) D)
      (hne : D.Nonempty) : ∃ C ∈ {C | P C}, ∀ A ∈ D, A ⊆ C := by
    refine ⟨⋃₀ D, ⟨(pairwiseDisjoint_sUnion hc.directedOn).mpr (fun A ha ↦ (hs ha).1),
      fun B ⟨A, ha, hB⟩ ↦ (hs ha).2.1 B hB, ?_, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
    · exact fun x ⟨B, ⟨A, ha, hB⟩, hxB⟩ ↦ (hs ha).2.2.1 (mem_sUnion_of_mem hxB hB)
    let r (C : Set (Set α)) := F \ ⋃₀ C
    have hr : Antitone r := fun _ _ h ↦ sdiff_subset_sdiff_right (sUnion_mono h)
    have h := hchain (image_subset_iff.mpr fun A ha ↦ (hs ha).2.2.2) (hr.isChain_image hc)
      (hne.image r)
    let : Nonempty D := hne.to_subtype
    simpa only [r, sInter_image, biInter_eq_iInter, sUnion_eq_iUnion (s := D), sUnion_iUnion,
      sdiff_iUnion] using h
  obtain ⟨C, -, hC⟩ := zorn_subset_nonempty _ upper ∅ (by simp [P, hF])
  obtain ⟨hd, hb, hUF, hr⟩ := hC.prop
  refine ⟨C, hd, hUF.antisymm fun x hx ↦ by_contra fun hxU ↦ ?_, hb⟩
  obtain ⟨B, hBR, hB, hxB⟩ := exists_minimal_nonempty_subset_mem hdiff hchain hr
    (show x ∈ F \ ⋃₀ C from ⟨hx, hxU⟩)
  have hdj : Disjoint B (⋃₀ C) := disjoint_sdiff_left.mono_left hBR
  have hnew : P (insert B C) := by
    refine ⟨hd.insert (fun A hA _ ↦ hdj.mono_right (subset_sUnion_of_mem hA)), ?_, ?_, ?_⟩
    · simpa [hB] using hb
    · simpa using union_subset (hBR.trans sdiff_subset) hUF
    simpa only [sUnion_insert, union_comm B, ← Set.sdiff_sdiff] using hdiff hr hB.prop.1 hBR
  exact hxU (mem_sUnion_of_mem hxB (hC.2 hnew (subset_insert B C) (mem_insert B C)))

end Set
