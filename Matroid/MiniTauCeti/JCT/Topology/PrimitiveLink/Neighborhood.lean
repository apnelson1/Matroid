module

public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.LocalAgreement
public import Matroid.MiniTauCeti.JCT.Topology.Circuit.CompactParametrization

/-!
# Sublinks in neighborhoods

An interior point of a primitive link has arbitrarily small subarcs with the same carrier germ.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Function unitInterval

variable {X : Type*} [TopologicalSpace X] {L K : Set X} {x y p : X}

/-- Shrink a primitive link about an interior point, retaining its ambient set germ. -/
theorem IsPrimitiveLink.exists_sublink_mem_nhds [T2Space L]
    (hL : IsPrimitiveLink L x y) (hp : p ∈ L \ {x, y})
    {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ A a b, IsPrimitiveLink A a b ∧ a ≠ b ∧ A ⊆ L ∩ N ∧
      p ∈ A \ {a, b} ∧ A =ᶠ[𝓝 p] L := by
  obtain ⟨P, hP, rfl⟩ := hL
  obtain ⟨t, ht, rfl⟩ := hP.range_diff_endpoints ▸ hp
  have hnhds : P ⁻¹' N ∩ Ioo (0 : I) 1 ∈ 𝓝 t :=
    inter_mem (P.continuous.continuousAt.preimage_mem_nhds hN) (isOpen_Ioo.mem_nhds ht)
  obtain ⟨⟨l, r⟩, ⟨hlt, htr⟩, hsub⟩ :=
    (nhds_basis_Ioo' (⟨0, ht.1⟩ : ∃ z : I, z < t) ⟨1, ht.2⟩).mem_iff.mp hnhds
  obtain ⟨a, hla, hat⟩ := exists_between hlt
  obtain ⟨b, htb, hbr⟩ := exists_between htr
  have hab : a < b := hat.trans htb
  have hsmall : Icc a b ⊆ P ⁻¹' N ∩ Ioo (0 : I) 1 :=
    fun s hs ↦ hsub ⟨hla.trans_le hs.1, hs.2.trans_lt hbr⟩
  have ha := (hsmall (left_mem_Icc.mpr hab.le)).2
  have hb := (hsmall (right_mem_Icc.mpr hab.le)).2
  have hne : P a ≠ P b := fun h ↦ hab.ne (hP.injOn_Ioo ha hb h)
  have hA : IsPrimitiveLink (range (P.subpath a b)) (P a) (P b) :=
    .of_injective (hP.injective_subpath hne)
  have hAL : range (P.subpath a b) ⊆ range P := by
    rw [P.range_subpath_of_le a b hab.le]
    exact image_subset_range ..
  have hpA : P t ∈ range (P.subpath a b) \ {P a, P b} := by
    refine ⟨?_, ?_⟩
    · rw [P.range_subpath_of_le a b hab.le]
      exact ⟨t, ⟨hat.le, htb.le⟩, rfl⟩
    · rintro (h | h)
      · exact hat.ne (hP.injOn_Ioo ha ht h.symm)
      · exact htb.ne (hP.injOn_Ioo ht hb h)
  refine ⟨_, _, _, hA, hne, ?_, hpA,
    hA.local_agreement hP.isPrimitiveLink hpA hp (Filter.Eventually.of_forall hAL)⟩
  intro z hz
  refine ⟨hAL hz, ?_⟩
  rw [P.range_subpath_of_le a b hab.le] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact (hsmall hs).1

/-- A compact separable circuit has a complementary subarc avoiding a prescribed point,
with the remaining circuit contained in any prescribed neighborhood of that point. -/
theorem IsCircuit.exists_complementary_sublink (hK : IsCircuit K) (hc : IsCompact K)
    [SeparableSpace K] (hp : p ∈ K) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ D a b, IsPrimitiveLink D a b ∧ a ≠ b ∧ D ⊆ K ∧ p ∉ D ∧ K \ D ⊆ N := by
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.mp hN
  obtain ⟨P, hP, hPK⟩ := hK.exists_isSimpleLoop hc hp
  obtain ⟨a, b, ha, hab, hb, hsmall⟩ := P.exists_subpath_compl_subset hO hpO hpO
  have hne : P a ≠ P b := fun heq ↦ hab.ne
    (hP ⟨ha.le, hab.trans hb⟩ ⟨(ha.trans hab).le, hb⟩ heq)
  refine ⟨range (P.subpath a b), P a, P b,
    .of_injective (hP.isPrimitive.injective_subpath hne), hne, ?_, ?_, ?_⟩
  · rw [← hPK, P.range_subpath_of_le a b hab.le]
    exact image_subset_range ..
  · rw [P.range_subpath_of_le a b hab.le]
    rintro ⟨t, ht, htp⟩
    have ht0 : t = 0 := hP ⟨(ha.le.trans ht.1), ht.2.trans_lt hb⟩
      ⟨le_rfl, zero_lt_one⟩ (htp.trans P.source.symm)
    exact (ha.trans_le ht.1).ne ht0.symm
  · rw [← hPK]
    exact hsmall.trans hON
