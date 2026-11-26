module

public import Matroid.ForMathlib.Data.Set.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

open Set Filter

lemma Ultrafilter.eventually_inter_eq_setOf_eventually {α ι : Type*}
    (p : Ultrafilter ι) (S : ι → Set α) {s : Set α} (hs : s.Finite) :
    ∀ᶠ i in p, S i ∩ s = {a | ∀ᶠ j in p, a ∈ S j} ∩ s := by
  have h (a : α) : ∀ᶠ i in p, (a ∈ S i ↔ ∀ᶠ j in p, a ∈ S j) := by
    by_cases ha : ∀ᶠ j in p, a ∈ S j
    · simp only [ha, iff_true]
    · simpa only [ha, iff_false] using p.eventually_not.mpr ha
  filter_upwards [hs.eventually_all.mpr (fun a _ ↦ h a)] with i hi
  ext a
  by_cases ha : a ∈ s
  · simp [ha, hi a ha]
  · simp [ha]

lemma Ultrafilter.eventually_iff_of_finite_support {α ι : Type*}
    (p : Ultrafilter ι) (S : ι → Set α) {s : Set α} (hs : s.Finite)
    {P : Set α → Prop} (hP : ∀ A B, A ∩ s = B ∩ s → (P A ↔ P B)) :
    (∀ᶠ i in p, P (S i)) ↔ P {a | ∀ᶠ i in p, a ∈ S i} := by
  have h := Filter.eventually_congr
    ((p.eventually_inter_eq_setOf_eventually S hs).mono fun i hi ↦ hP (S i) _ hi)
  simpa only [eventually_const] using h

lemma Set.exists_forall_of_finite_satisfiable {α ι : Type*} {P : ι → Set α → Prop}
    (hP : ∀ i (p : Ultrafilter (Set α)), (∀ᶠ (S : Set α) in p, P i S) →
      P i {a | ∀ᶠ (S : Set α) in p, a ∈ S})
    (hsat : ∀ t : Finset ι, ∃ S : Set α, ∀ i ∈ t, P i S) :
    ∃ S : Set α, ∀ i, P i S := by
  classical
  choose S hS using hsat
  let p := (Ultrafilter.of (atTop : Filter (Finset ι))).map S
  refine ⟨{a | ∀ᶠ (T : Set α) in p, a ∈ T}, fun i ↦ hP i p ?_⟩
  change ∀ᶠ t in Ultrafilter.of (atTop : Filter (Finset ι)), P i (S t)
  apply (Ultrafilter.of_le _) _
  filter_upwards [eventually_ge_atTop {i}] with t ht
  exact hS t i (ht (Finset.mem_singleton_self i))

lemma Set.mem_range_iff_finite_restrictions {α β : Type*} {f : Set α → Set β} {F : Set β}
    (hf : ∀ b (p : Ultrafilter (Set α)), (∀ᶠ (S : Set α) in p, b ∈ f S ↔ b ∈ F) →
      (b ∈ f {a | ∀ᶠ (S : Set α) in p, a ∈ S} ↔ b ∈ F)) :
    F ∈ range f ↔ ∀ t : Finset β, ∃ S, ∀ b ∈ t, b ∈ f S ↔ b ∈ F := by
  refine ⟨fun ⟨S, hS⟩ t ↦ ⟨S, fun _ _ ↦ by rw [hS]⟩, fun h ↦ ?_⟩
  obtain ⟨S, hS⟩ := Set.exists_forall_of_finite_satisfiable hf h
  exact ⟨S, Set.ext hS⟩

lemma Set.sInter_mem_range {α β : Type*} {f : Set α → Set β} {C : Set (Set β)}
    (hC : C ⊆ range f) (hd : DirectedOn (· ⊇ ·) C) (hne : C.Nonempty)
    (hf : ∀ b (p : Ultrafilter (Set α)), (∀ᶠ (S : Set α) in p, b ∈ f S ↔ b ∈ ⋂₀ C) →
      (b ∈ f {a | ∀ᶠ (S : Set α) in p, a ∈ S} ↔ b ∈ ⋂₀ C)) : ⋂₀ C ∈ range f := by
  apply (Set.mem_range_iff_finite_restrictions hf).mpr
  intro t
  obtain ⟨A, hAC, hA⟩ := hd.exists_inter_eq_sInter hne t.finite_toSet.sdiff
  obtain ⟨S, rfl⟩ := hC hAC
  exact ⟨S, fun b hb ↦ by simpa [hb] using Set.ext_iff.mp hA b⟩
