module

public import Matroid.GraphTheory.GraphTopology.Defs

@[expose] public section

open Set Function Topology Set.Notation
open scoped GraphLike

section Finite

variable {X : Type*} [TopologicalSpace X] {S V e : Set X} {E : Set (Set X)} [T2Space S]

private theorem isTotallySeparated_preimage_of_finite (hZ : V.Finite) :
    IsTotallySeparated (S ↓∩ V) := by
  have hZ' : (S ↓∩ V).Finite := hZ.preimage Subtype.val_injective.injOn
  intro x hx y hy hxy
  obtain ⟨U, V, hU, hV, hxU, hrestV, hd⟩ :=
    SeparatedNhds.of_finite (finite_singleton x) (hZ'.sdiff (t := {x}))
      (Set.disjoint_left.mpr fun z hz hrest ↦ hrest.2 hz)
  refine ⟨U, V, hU, hV, hxU (by simp), hrestV ⟨hy, by simpa using hxy.symm⟩, ?_, hd⟩
  intro z hz
  obtain rfl | hzx := eq_or_ne z x
  · exact Or.inl (hxU (by simp))
  · exact Or.inr (hrestV ⟨hz, hzx⟩)

private theorem isOpen_preimage_sdiff_of_finite (hZ : V.Finite) (hD : E.Finite)
    (hcover : S = V ∪ ⋃₀ E) (hcompact : ∀ d ∈ E, IsCompact d)
    (hdisj : E.Pairwise fun d d' ↦ Disjoint (d \ V) (d' \ V)) (he : e ∈ E) :
    IsOpen (S ↓∩ (e \ V)) := by
  have hsub (d) (hd : d ∈ E) : d ⊆ S :=
    hcover ▸ subset_union_of_subset_right (subset_sUnion_of_mem hd) V
  have heq : S ↓∩ (e \ V) = (S ↓∩ V ∪ ⋃ d ∈ E \ {e}, S ↓∩ d)ᶜ := by
    ext x
    simp only [mem_preimage, mem_sdiff, mem_compl_iff, mem_union, mem_iUnion,
      mem_singleton_iff, not_or, not_exists]
    refine ⟨fun ⟨hxe, hxZ⟩ ↦ ?_, fun ⟨hxZ, hother⟩ ↦ ?_⟩
    · exact ⟨hxZ, fun d hd hxd ↦ (hdisj hd.1 he hd.2).notMem_of_mem_left ⟨hxd, hxZ⟩ ⟨hxe, hxZ⟩⟩
    obtain ⟨d, hd, hxd⟩ := ((hcover ▸ x.2 : x.1 ∈ V ∪ ⋃₀ E).resolve_left hxZ)
    obtain rfl | hde := eq_or_ne d e
    · exact ⟨hxd, hxZ⟩
    · exact (hother d ⟨hd, hde⟩ hxd).elim
  rw [heq]
  refine (IsClosed.union ?_ ?_).isOpen_compl
  · exact (hZ.preimage Subtype.val_injective.injOn).isClosed
  exact (hD.subset sdiff_subset).isClosed_biUnion fun d hd ↦
    (IsInducing.subtypeVal.isCompact_preimage' (hcompact d hd.1)
      (by simpa only [Subtype.range_coe] using hsub d hd.1)).isClosed

end Finite

namespace GraphLike

variable {X : Type*} [TopologicalSpace X] {S V e : Set X} {G : GraphLike X} {E : Set (Set X)}
  {x a b : X}

structure IsLinkDecomposition (S V : Set X) (E : Set (Set X)) : Prop where
  cover : S = V ∪ ⋃₀ E
  link ⦃e : Set X⦄ : e ∈ E → ∃ a b, IsPrimitiveLink e a b ∧ e ∩ V = {a, b}
  separated : IsTotallySeparated (S ↓∩ V)
  interior_open ⦃e : Set X⦄ : e ∈ E → IsOpen (S ↓∩ (e \ V))

namespace IsLinkDecomposition

theorem subset_carrier (h : IsLinkDecomposition S V E) (he : e ∈ E) : e ⊆ S :=
  (subset_sUnion_of_mem he).trans <| h.cover ▸ subset_union_right

theorem component_spec [T2Space S] (h : IsLinkDecomposition S V E) (hxS : x ∈ S) (hxV : x ∉ V) :
    ∃ d ∈ E, connectedComponentIn (S \ V) x = d \ V ∧
      S ∩ closure (connectedComponentIn (S \ V) x) = d := by
  obtain ⟨d, hd, hxd⟩ := (h.cover ▸ hxS).resolve_left hxV
  obtain ⟨a, b, hl, hv⟩ := h.link hd
  have hc :=
    hl.connectedComponentIn_sdiff_eq (h.subset_carrier hd) hv (h.interior_open hd) ⟨hxd, hxV⟩
  exact ⟨d, hd, hc, hc ▸ hl.inter_closure_sdiff_eq (h.subset_carrier hd) hv⟩

theorem edgeSet_eq (h : IsLinkDecomposition G.carrier V(G) E) : E(G) = E := by
  ext d
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, -, hclosure⟩ := component_spec h hx.1 hx.2
    exact hclosure.symm ▸ he
  obtain ⟨a, b, hl, hv⟩ := h.link hd
  obtain ⟨x, hxd, hxV⟩ : (d \ V(G)).Nonempty := by
    rw [← sdiff_self_inter, hv]
    exact hl.diff_endpoints_nonempty
  refine ⟨x, ⟨h.subset_carrier hd hxd, hxV⟩, ?_⟩
  rw [hl.connectedComponentIn_sdiff_eq (h.subset_carrier hd) hv (h.interior_open hd) ⟨hxd, hxV⟩,
    hl.inter_closure_sdiff_eq (h.subset_carrier hd) hv]

@[simps (attr := grind =)]
def toGraphLike [T2Space S] (h : IsLinkDecomposition S V E) : GraphLike X where
  carrier := S
  vertexSet := V
  t2Space := inferInstance
  subset := h.cover ▸ subset_union_left
  isClosed := by
    rw [← isOpen_compl_iff]
    convert isOpen_biUnion h.interior_open
    grind [h.cover, mem_iUnion]
  isTotallySeparated := h.separated
  interior_isOpen' x hx := by
    obtain ⟨d, hd, hcomponent, -⟩ := component_spec h hx.1 hx.2
    exact hcomponent ▸ h.interior_open hd
  exists_IsPrimitiveLink' x hx := by
    obtain ⟨d, hd, hcomponent, hclosure⟩ := component_spec h hx.1 hx.2
    obtain ⟨a, b, hl, hv⟩ := h.link hd
    have ha : a ∈ V := (show a ∈ d ∩ V from hv.symm ▸ mem_insert _ _).2
    have hb : b ∈ V := (show b ∈ d ∩ V from hv.symm ▸ mem_insert_of_mem _ rfl).2
    dsimp only
    rw [hclosure, hcomponent]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by rw [sdiff_sdiff_right_self, hv], hl⟩

@[simp, grind =]
theorem toGraphLike_edgeSet [T2Space S] (h : IsLinkDecomposition S V E) : E(h.toGraphLike) = E :=
  edgeSet_eq h

theorem unique [T2Space S] {D' : Set (Set X)} (h : IsLinkDecomposition S V E)
    (h' : IsLinkDecomposition S V D') : E = D' := by
  let G := h.toGraphLike
  exact h.edgeSet_eq.symm.trans (h'.edgeSet_eq (G := G))

theorem ofFinite [T2Space S] (hZ : V.Finite) (hD : E.Finite) (hS : S = V ∪ ⋃₀ E)
    (hlink : ∀ e ∈ E, ∃ a b, IsPrimitiveLink e a b ∧ e ∩ V = {a, b})
    (hdisj : E.Pairwise fun d f ↦ Disjoint (d \ V) (f \ V)) : IsLinkDecomposition S V E := by
  refine ⟨hS, hlink, isTotallySeparated_preimage_of_finite hZ, fun e he ↦ ?_⟩
  refine isOpen_preimage_sdiff_of_finite hZ hD hS (fun d hd ↦ ?_) hdisj he
  obtain ⟨a, b, hl, -⟩ := hlink d hd
  exact hl.isCompact

theorem ofFiniteIndexed [T2Space S] {ι : Type*} [Finite ι] {L : ι → Set X} (hZ : V.Finite)
    (hS : S = V ∪ ⋃ i, L i) (hlink : ∀ i, ∃ a b, IsPrimitiveLink (L i) a b ∧ L i ∩ V = {a, b})
    (hdisj : Pairwise fun i j ↦ Disjoint (L i \ V) (L j \ V)) :
    IsLinkDecomposition S V (range L) := by
  refine ofFinite hZ (finite_range L) ?_ ?_ ?_
  · rw [hS, sUnion_range]
  · rintro _ ⟨i, rfl⟩
    exact hlink i
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hdf
  exact hdisj fun hij ↦ hdf (congrArg L hij)

theorem toGraphLike_finite [T2Space S] (h : IsLinkDecomposition S V E) (hZ : V.Finite)
    (hD : E.Finite) : h.toGraphLike.Finite := by
  refine ⟨hZ, ?_⟩
  rw [h.toGraphLike_edgeSet]
  exact hD

end IsLinkDecomposition
end GraphLike
