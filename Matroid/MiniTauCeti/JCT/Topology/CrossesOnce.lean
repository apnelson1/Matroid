module

public import Matroid.MiniTauCeti.JCT.Topology.Crossing

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {S T C : Set X} {p : X}

namespace Set

def StraddlesAt (T S : Set X) (p : X) : Prop :=
  ∃ U, frontier U =ᶠ[𝓝 p] S ∧ p ∈ boundaryCrossings T U

namespace StraddlesAt

lemma mem_inter (h : StraddlesAt T S p) : p ∈ T ∩ S := by
  obtain ⟨U, hU, hp⟩ := h
  exact ⟨hp.1.1, hU.self_of_nhds.mp hp.1.2⟩

lemma mem_left (h : StraddlesAt T S p) : p ∈ T := h.mem_inter.1

lemma mem_right (h : StraddlesAt T S p) : p ∈ S := h.mem_inter.2

lemma of_mem_boundaryCrossings {U : Set X} (hfront : frontier U =ᶠ[𝓝 p] S)
    (hp : p ∈ boundaryCrossings T U) : StraddlesAt T S p :=
  ⟨U, hfront, hp⟩

lemma congr (h : StraddlesAt T S p) {T' S' : Set X}
    (hT : T =ᶠ[𝓝 p] T') (hS : S =ᶠ[𝓝 p] S') : StraddlesAt T' S' p := by
  obtain ⟨U, hU, hp⟩ := h
  exact of_mem_boundaryCrossings (hU.trans hS)
    ((mem_boundaryCrossings_congr_germs hT Filter.EventuallyEqSet.rfl).mp hp)

lemma mem_boundaryCrossings (h : StraddlesAt T S p) {V : Set X}
    (hfront : frontier V =ᶠ[𝓝 p] S) (hlocal : PreconnectedSidesAt V p) :
    p ∈ boundaryCrossings T V := by
  obtain ⟨U, hU, hp⟩ := h
  exact mem_boundaryCrossings_of_frontier_eventuallyEq hp (hU.trans hfront.symm) hlocal

end StraddlesAt

def CrossesOnce (T S : Set X) : Prop :=
  ∃ p, T ∩ S = {p} ∧ StraddlesAt T S p

lemma crossesOnce_iff : CrossesOnce T S ↔ ∃ p, T ∩ S = {p} ∧ StraddlesAt T S p :=
  Iff.rfl

lemma crossesOnce_iff_forall : CrossesOnce T S ↔
    (∃ p, T ∩ S = {p}) ∧ ∀ p ∈ T ∩ S, StraddlesAt T S p := by
  constructor
  · rintro h
    obtain ⟨p, hp, hstr⟩ := crossesOnce_iff.mp h
    refine ⟨⟨p, hp⟩, fun q hq ↦ ?_⟩
    have : q = p := mem_singleton_iff.mp (hp ▸ hq)
    exact this ▸ hstr
  · rintro ⟨⟨p, hp⟩, hstr⟩
    exact crossesOnce_iff.mpr ⟨p, hp, hstr p (hp.symm ▸ mem_singleton p)⟩

namespace CrossesOnce

lemma inter_nonempty (h : CrossesOnce T S) : (T ∩ S).Nonempty := by
  obtain ⟨p, hp⟩ := (crossesOnce_iff_forall.mp h).1
  rw [hp]
  exact singleton_nonempty p

lemma not_disjoint (h : CrossesOnce T S) : ¬ Disjoint T S :=
  not_disjoint_iff_nonempty_inter.mpr h.inter_nonempty

lemma inter_subsingleton (h : CrossesOnce T S) : (T ∩ S).Subsingleton := by
  obtain ⟨p, hp⟩ := (crossesOnce_iff_forall.mp h).1
  rw [hp]
  exact subsingleton_singleton

lemma straddlesAt (h : CrossesOnce T S) (hp : p ∈ T ∩ S) : StraddlesAt T S p :=
  (crossesOnce_iff_forall.mp h).2 p hp

lemma congr_right (h : CrossesOnce T S) (hinter : T ∩ C = T ∩ S)
    (hgerm : ∀ p ∈ T ∩ S, S =ᶠ[𝓝 p] C) : CrossesOnce T C := by
  obtain ⟨⟨p, hp⟩, hstr⟩ := crossesOnce_iff_forall.mp h
  apply crossesOnce_iff_forall.mpr
  refine ⟨⟨p, hinter.trans hp⟩, fun q hq ↦ ?_⟩
  have hq' : q ∈ T ∩ S := hinter ▸ hq
  exact (hstr q hq').congr Filter.EventuallyEqSet.rfl (hgerm q hq')

lemma boundaryCrossings_eq_inter (h : CrossesOnce T S) {V : Set X}
    (hfront : frontier V = S) (hlocal : ∀ p ∈ T ∩ S, PreconnectedSidesAt V p) :
    boundaryCrossings T V = T ∩ S := by
  apply Subset.antisymm
  · exact fun q hq ↦ ⟨hq.1.1, hfront ▸ hq.1.2⟩
  · intro p hp
    exact (h.straddlesAt hp).mem_boundaryCrossings
      (by rw [hfront]) (hlocal p hp)

end CrossesOnce

end Set

lemma Topology.IsOpenEmbedding.straddlesAt_preimage_iff {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) {A B : Set Y} :
    StraddlesAt (f ⁻¹' A) (f ⁻¹' B) p ↔ StraddlesAt A B (f p) := by
  have frontier_pre := hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous
  have crossing_pre := hf.isOpenMap.preimage_boundaryCrossings hf.continuous
  constructor
  · rintro ⟨U, hg, hc⟩
    refine ⟨f '' U, ?_, ?_⟩
    · rw [← hf.map_nhds_eq p]
      apply Filter.eventually_map.mpr
      change f ⁻¹' frontier (f '' U) =ᶠ[𝓝 p] f ⁻¹' B
      rwa [frontier_pre, hf.injective.preimage_image]
    · change p ∈ f ⁻¹' boundaryCrossings A (f '' U)
      rwa [← crossing_pre, hf.injective.preimage_image]
  · rintro ⟨V, hg, hc⟩
    refine ⟨f ⁻¹' V, ?_, ?_⟩
    · rw [← frontier_pre]
      exact hf.continuous.continuousAt.eventually hg
    · rwa [crossing_pre]
