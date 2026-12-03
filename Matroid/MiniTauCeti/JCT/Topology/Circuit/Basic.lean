module

public import Mathlib.Topology.Connected.Basic

@[expose] public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y} {f : X → Y}

structure IsCircuit (S : Set X) : Prop where
  isConnected : IsConnected S
  puncture_isConnected ⦃x : X⦄ : x ∈ S → IsConnected (S \ {x})
  pair_puncture_not_isPreconnected ⦃a b : X⦄ : a ∈ S → b ∈ S → a ≠ b → ¬ IsPreconnected (S \ {a, b})

namespace IsCircuit

lemma nonempty (hS : IsCircuit S) : S.Nonempty := hS.isConnected.nonempty

lemma nontrivial (hS : IsCircuit S) : S.Nontrivial := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨y, hy, hyx⟩ := (hS.puncture_isConnected hx).nonempty
  exact ⟨x, hx, y, hy, fun h ↦ hyx (by simpa using h.symm)⟩

lemma isPreconnected (hS : IsCircuit S) : IsPreconnected S := hS.isConnected.isPreconnected

lemma isConnected_sdiff_singleton (hS : IsCircuit S) (x : X) : IsConnected (S \ {x}) := by
  by_cases hx : x ∈ S
  · exact hS.puncture_isConnected hx
  simpa [sdiff_singleton_eq_self hx] using hS.isConnected

end IsCircuit

theorem Topology.IsEmbedding.isCircuit_image (hf : IsEmbedding f) :
    IsCircuit (f '' S) ↔ IsCircuit S := by
  have hconn (A : Set X) : IsConnected (f '' A) ↔ IsConnected A := by
    simp only [IsConnected, image_nonempty, hf.isInducing.isPreconnected_image]
  refine ⟨fun hS ↦ ⟨(hconn S).mp hS.isConnected, fun x hx ↦ ?_, fun a b ha hb hab hpre ↦ ?_⟩,
    fun hS ↦ ⟨(hconn S).mpr hS.isConnected, ?_, ?_⟩⟩
  · rw [← hconn (S \ {x})]
    simpa only [image_sdiff hf.injective, image_singleton] using
      hS.puncture_isConnected (mem_image_of_mem f hx)
  · apply hS.pair_puncture_not_isPreconnected (mem_image_of_mem f ha)
      (mem_image_of_mem f hb) (hf.injective.ne hab)
    simpa only [image_sdiff hf.injective, image_pair] using
      hpre.image f hf.continuous.continuousOn
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [image_sdiff hf.injective, image_singleton] using
      (hconn (S \ {x})).mpr (hS.puncture_isConnected hx)
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab hpre
  refine hS.pair_puncture_not_isPreconnected ha hb (fun h ↦ hab (congrArg f h)) ?_
  rw [← hf.isInducing.isPreconnected_image]
  simpa only [image_sdiff hf.injective, image_pair] using hpre

theorem isCircuit_iff_subtype : IsCircuit S ↔ IsCircuit (univ : Set ↥S) := by
  simpa using (IsEmbedding.subtypeVal (p := (· ∈ S))).isCircuit_image (S := univ)

theorem isCircuit_preimage_subtypeVal_iff {T : Set X} (hST : S ⊆ T) :
    IsCircuit ((Subtype.val : ↥T → X) ⁻¹' S) ↔ IsCircuit S := by
  simpa only [Subtype.image_preimage_val, inter_eq_right.mpr hST] using
    (IsEmbedding.subtypeVal.isCircuit_image (S := (Subtype.val : ↥T → X) ⁻¹' S)).symm

theorem isCircuit_image_iff (hf : IsEmbedding (fun x : ↥S ↦ f x)) :
    IsCircuit (f '' S) ↔ IsCircuit S := by
  rw [isCircuit_iff_subtype (S := S)]
  simpa only [image_univ, ← image_eq_range] using hf.isCircuit_image (S := univ)

alias ⟨_, IsCircuit.image⟩ := isCircuit_image_iff

theorem isCircuit_iff_of_homeomorph (e : ↥S ≃ₜ ↥T) : IsCircuit S ↔ IsCircuit T := by
  rw [isCircuit_iff_subtype (S := S), isCircuit_iff_subtype (S := T)]
  simpa using (e.isEmbedding.isCircuit_image (S := univ)).symm

alias ⟨IsCircuit.homeomorph_carrier, _⟩ := isCircuit_iff_of_homeomorph
