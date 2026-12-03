module

public import Matroid.ForMathlib.Topology.IsEmbeddingOn
public import Matroid.GraphTheory.GraphTopology.Defs

import Matroid.ForMathlib.Card
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent

@[expose] public section

open Set Function TopologicalSpace Topology Set.Notation

variable {X : Type*} [TopologicalSpace X] {F K S e f : Set X} {G H : GraphLike X} {x y : X}

lemma _root_.IsConnected.foo {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hc : IsClopen (S ↓∩ T)) (hS : IsConnected S) (hinter : (S ∩ T).Nonempty) : S ⊆ T := by
  rw [isConnected_iff_connectedSpace] at hS
  rw [← Subtype.preimage_coe_nonempty] at hinter
  simpa using hc.eq_univ (by grind)

lemma _root_.Path.eq_range_of_isConnected {γ : Path x y} [T2Space ↥(range γ)] {K : Set X}
    (hγ : Injective γ) (hconn : IsConnected K) (hK : K ⊆ range γ) (hx : x ∈ K) (hy : y ∈ K) :
    K = range γ := by
  refine hK.antisymm ?_
  convert γ.image_Icc_subset_of_isConnected hγ hconn hK (t₁ := 0) (t₂ := 1) (by simpa) (by simpa)
  rw [unitInterval.Icc_eq_univ, image_univ]

namespace GraphLike

@[ext]
lemma ext (hS : G.carrier = H.carrier) (hZ : G.vertexSet = H.vertexSet) : G = H := by
  cases G
  cases H
  cases hS
  cases hZ
  rfl

instance : IsPartialOrder (GraphLike X) GraphLike.finer where
  refl _ := ⟨rfl, Subset.rfl⟩
  trans _ _ _ hGH hHK := ⟨hGH.1.trans hHK.1, hGH.2.trans hHK.2⟩
  antisymm _ _ hGH hHG := ext hGH.1 (hGH.2.antisymm hHG.2)

@[simp] lemma componentClosure_mem_edgeSet (hxG : x ∈ G.carrier) (hxV : x ∉ V(G)) :
    G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) x) ∈ E(G) := ⟨x, ⟨hxG, hxV⟩, rfl⟩

@[simp] lemma edgeInterior_componentClosure (G) (x : X) :
    G.edgeInterior (G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) x)) =
      connectedComponentIn (G.carrier \ V(G)) x := by
  convert (closure_connectedComponentIn_inter (U := G.carrier \ V(G)) (r := x)) using 1
  ext y
  simp only [edgeInterior, mem_sdiff, mem_inter_iff]
  tauto

@[simp] lemma edgeBoundary_componentClosure (G) (x : X) :
    G.edgeBoundary (G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) x)) =
      (G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) x)) \
        connectedComponentIn (G.carrier \ V(G)) x := by
  refine (sdiff_sdiff_right_self _ _).symm.trans ?_
  congr
  nth_rw 2 [← edgeInterior_componentClosure]
  rfl

lemma edge_subset (he : e ∈ E(G)) : e ⊆ G.carrier := by
  obtain ⟨c, hc, rfl⟩ := he
  exact inter_subset_left

lemma edgeInterior_subset_edge (G : GraphLike X) (e : Set X) : G.edgeInterior e ⊆ e := sdiff_subset

lemma edgeBoundary_subset_edge (G : GraphLike X) (e : Set X) : G.edgeBoundary e ⊆ e :=
  inter_subset_left

lemma edgeInterior_disjoint_vertexSet (G : GraphLike X) (e : Set X) :
    Disjoint (G.edgeInterior e) V(G) := disjoint_sdiff_left

lemma edgeBoundary_subset_vertexSet (G : GraphLike X) (e : Set X) : G.edgeBoundary e ⊆ V(G) :=
  inter_subset_right

lemma edgeInterior_subset (he : e ∈ E(G)) : G.edgeInterior e ⊆ G.carrier :=
  (G.edgeInterior_subset_edge e).trans (G.edge_subset he)

lemma edgeBoundary_subset (he : e ∈ E(G)) : G.edgeBoundary e ⊆ G.carrier :=
  (G.edgeBoundary_subset_edge e).trans (G.edge_subset he)

@[simp]
lemma sdiff_edgeInterior_eq_edgeBoundary (G : GraphLike X) (e : Set X) :
    e \ G.edgeInterior e = G.edgeBoundary e := sdiff_sdiff_right_self

lemma edgeInterior_nonempty (he : e ∈ E(G)) : (G.edgeInterior e).Nonempty := by
  obtain ⟨c, hc, rfl⟩ := he
  rw [edgeInterior_componentClosure]
  exact ⟨c, mem_connectedComponentIn hc⟩

lemma edgeInterior_eq_connectedComponentIn (he : e ∈ E(G)) (hx : x ∈ G.edgeInterior e) :
    G.edgeInterior e = connectedComponentIn (G.carrier \ V(G)) x := by
  obtain ⟨p, hp, rfl⟩ := he
  rw [edgeInterior_componentClosure] at hx ⊢
  exact connectedComponentIn_eq hx

lemma edge_nonempty (he : e ∈ E(G)) : e.Nonempty :=
  (G.edgeInterior_nonempty he).mono (G.edgeInterior_subset_edge e)

lemma edgeInterior_isConnected (he : e ∈ E(G)) : IsConnected (G.edgeInterior e) := by
  obtain ⟨c, hc, rfl⟩ := he
  rwa [edgeInterior_componentClosure, isConnected_connectedComponentIn_iff]

lemma edgeInterior_eq_connectedComponentIn_of_subset (he : e ∈ E(G)) (heS : e ⊆ S) (hSG : S ⊆ G)
    (hx : x ∈ G.edgeInterior e) : G.edgeInterior e = connectedComponentIn (S \ V(G)) x := by
  refine subset_antisymm ((G.edgeInterior_isConnected he).isPreconnected.subset_connectedComponentIn
    hx (fun _ hy ↦ ⟨heS hy.1, hy.2⟩)) ?_
  rw [G.edgeInterior_eq_connectedComponentIn he hx]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left hSG)

lemma interior_isOpen (he : e ∈ E(G)) : IsOpen (G.carrier ↓∩ G.edgeInterior e) := by
  obtain ⟨c, hc, rfl⟩ := he
  simpa only [edgeInterior_componentClosure] using G.interior_isOpen' c hc

lemma carrier_eventuallyEq_edge (he : e ∈ E(G)) (hx : x ∈ G.edgeInterior e) :
    G.carrier =ᶠ[𝓝 x] e := by
  obtain ⟨U, hU, hpre⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp (G.interior_isOpen he)
  have hmem (y : G.carrier) : y.1 ∈ U ↔ y.1 ∈ G.edgeInterior e := by
    change y ∈ Subtype.val ⁻¹' U ↔ y ∈ Subtype.val ⁻¹' G.edgeInterior e
    rw [hpre]
  have hxU := (hmem ⟨x, G.edge_subset he hx.1⟩).mpr hx
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact ⟨fun hyG ↦ ((hmem ⟨y, hyG⟩).mp hy).1, fun hy ↦ G.edge_subset he hy⟩

lemma exists_IsPrimitiveLink (he : e ∈ E(G)) :
    ∃ x ∈ V(G), ∃ y ∈ V(G), G.edgeBoundary e = {x, y} ∧ IsPrimitiveLink e x y := by
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨x, y, hb, hl⟩ := G.exists_IsPrimitiveLink' c hc
  exact ⟨x, x.2, y, y.2, (G.edgeBoundary_componentClosure c).trans hb, hl⟩

lemma exists_isLink (he : e ∈ E(G)) : ∃ x y, G.IsLink e x y := by
  obtain ⟨x, -, y, -, hb, -⟩ := G.exists_IsPrimitiveLink he
  exact ⟨x, y, he, hb⟩

namespace IsLink

lemma edge_mem (h : G.IsLink e x y) : e ∈ E(G) := h.1

lemma boundary_eq (h : G.IsLink e x y) : G.edgeBoundary e = {x, y} := h.2

lemma interior_eq (h : G.IsLink e x y) : G.edgeInterior e = e \ {x, y} := by
  rw [edgeInterior, sdiff_eq_sdiff_iff_inf_eq_inf, ← h.boundary_eq]
  exact (inter_eq_right.mpr (G.edgeBoundary_subset_edge e)).symm

lemma left_mem (h : G.IsLink e x y) : x ∈ V(G) :=
  (G.edgeBoundary_subset_vertexSet e) (h.2.symm ▸ mem_insert x {y})

lemma right_mem (h : G.IsLink e x y) : y ∈ V(G) :=
  (G.edgeBoundary_subset_vertexSet e) (h.2.symm ▸ mem_insert_of_mem _ (mem_singleton y))

lemma isPrimitiveLink (h : G.IsLink e x y) : IsPrimitiveLink e x y := by
  obtain ⟨a, ha, b, hb, hab, hl⟩ := G.exists_IsPrimitiveLink h.edge_mem
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_eq_pair_iff.mp (hab.symm.trans h.boundary_eq)
    <;> grind [isPrimitiveLink_comm]

@[symm] lemma symm (h : G.IsLink e x y) : G.IsLink e y x := ⟨h.1, h.2.trans (pair_comm _ _)⟩

end IsLink

lemma exists_isOpenEmbedding_edgeInterior (he : e ∈ E(G)) :
    ∃ f : Ioo (0 : unitInterval) 1 → G.carrier, IsOpenEmbedding f ∧
      range f = G.carrier ↓∩ G.edgeInterior e := by
  obtain ⟨a, ha, b, hb, hboundary, hlink⟩ := G.exists_IsPrimitiveLink he
  obtain ⟨P, hP, hPrange⟩ := hlink.restrictSubtype (G.edge_subset he)
  suffices hrange : range (P ∘ Subtype.val) = G.carrier ↓∩ G.edgeInterior e from
    ⟨P ∘ Subtype.val, ⟨IsEmbedding.subtypeVal.comp hP.isOpenEmbedding_interior.isEmbedding,
      hrange.symm ▸ G.interior_isOpen he⟩, hrange⟩
  rw [range_comp, Subtype.range_coe]
  change P.Interior = _
  rw [← hP.range_diff_endpoints, hPrange]
  ext ⟨z, hz⟩
  simp only [mem_sdiff, mem_preimage, mem_insert_iff, Subtype.ext_iff, mem_singleton_iff, not_or,
    edgeInterior, preimage_sdiff, and_congr_right_iff]
  clear hP hPrange P hlink ha hb
  grind [Set.ext_iff.mp hboundary z, edgeBoundary]

lemma edge_path_range_injective (he : e ∈ E(G)) (hb : G.edgeBoundary e = {x, y}) (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ ∧ range γ = e :=
  (isPrimitiveLink_iff_exists_injective hxy).mp (IsLink.isPrimitiveLink ⟨he, hb⟩)

lemma edge_isCompact (he : e ∈ E(G)) : IsCompact e := by
  obtain ⟨x, _, y, _, _, h⟩ := G.exists_IsPrimitiveLink he
  exact h.isCompact

lemma edge_isConnected (he : e ∈ E(G)) : IsConnected e := by
  obtain ⟨_, _, _, _, _, h⟩ := G.exists_IsPrimitiveLink he
  exact h.isConnected

lemma edgeBoundary_encard_le_two (he : e ∈ E(G)) : (G.edgeBoundary e).encard ≤ 2 := by
  obtain ⟨x, _, y, _, hb, _⟩ := G.exists_IsPrimitiveLink he
  simp [hb]

lemma edgeBoundary_finite (he : e ∈ E(G)) : (G.edgeBoundary e).Finite :=
  finite_of_encard_le_coe <| G.edgeBoundary_encard_le_two he

lemma edgeInterior_disjoint (he : e ∈ E(G)) (hf : f ∈ E(G)) (hne : e ≠ f) :
    Disjoint (G.edgeInterior e) (G.edgeInterior f) := by
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨d, hd, rfl⟩ := hf
  rw [edgeInterior_componentClosure, edgeInterior_componentClosure]
  exact disjoint_connectedComponentIn_of_ne (fun h ↦ hne (h ▸ rfl))

lemma edge_inter_subset_vertexSet (he : e ∈ E(G)) (hf : f ∈ E(G)) (hne : e ≠ f) :
    e ∩ f ⊆ V(G) := by
  rintro x ⟨hxe, hxf⟩
  by_contra hxV
  exact (G.edgeInterior_disjoint he hf hne).notMem_of_mem_left ⟨hxe, hxV⟩ ⟨hxf, hxV⟩

lemma setOf_edge_subset_sUnion_eq {C : Set (Set X)} (hC : C ⊆ E(G)) :
    {e | e ∈ E(G) ∧ e ⊆ ⋃₀ C} = C := by
  refine subset_antisymm (fun e ⟨he, hes⟩ ↦ ?_) fun e he ↦ ⟨hC he, subset_sUnion_of_mem he⟩
  obtain ⟨x, hxe, hxV⟩ := G.edgeInterior_nonempty he
  obtain ⟨f, hf, hxf⟩ := mem_sUnion.mp (hes hxe)
  by_contra heC
  exact hxV (G.edge_inter_subset_vertexSet he (hC hf) (fun h ↦ heC (h ▸ hf)) ⟨hxe, hxf⟩)

lemma edge_eq_of_mem_edgeInterior (he : e ∈ E(G)) (hf : f ∈ E(G))
    (hx : x ∈ G.edgeInterior e) (hy : x ∈ G.edgeInterior f) : e = f := by
  by_contra h
  exact (G.edgeInterior_disjoint he hf h).notMem_of_mem_left hx hy

lemma edgeInterior_injOn (G : GraphLike X) : InjOn G.edgeInterior E(G) := by
  rintro e he f hf hne
  obtain ⟨x, hx⟩ := G.edgeInterior_nonempty he
  exact edge_eq_of_mem_edgeInterior he hf hx (hne ▸ hx)

lemma edgeInterior_pairwise_disjoint (G : GraphLike X) :
    E(G).Pairwise (fun e f ↦ Disjoint (G.edgeInterior e) (G.edgeInterior f)) := by
  rintro e he f hf hne
  rw [disjoint_left]
  rintro x hxe hxf
  exact hne <| G.edgeInterior_injOn he hf <| (G.edgeInterior_eq_connectedComponentIn he hxe).trans
    (G.edgeInterior_eq_connectedComponentIn hf hxf).symm

lemma edge_eq_inter_closure_edgeInterior (he : e ∈ E(G)) :
    G.carrier ∩ closure (G.edgeInterior e) = e := by
  obtain ⟨c, hc, rfl⟩ := he
  rw [edgeInterior_componentClosure]

lemma edge_subset_closure_edgeInterior (he : e ∈ E(G)) : e ⊆ closure (G.edgeInterior e) :=
  fun _ hx ↦ ((G.edge_eq_inter_closure_edgeInterior he).symm ▸ hx).right

attribute [simp] Subtype.preimage_coe_nonempty

theorem edge_subset_iff_inter_edgeInterior_nonempty (he : e ∈ E(G)) (hc : IsClosed (e ↓∩ K))
    (ho : IsOpen (G.edgeInterior e ↓∩ K)) : e ⊆ K ↔ (K ∩ G.edgeInterior e).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hpK, hp⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := G.edgeInterior_nonempty he
    exact ⟨p, h hp.1, hp⟩
  have hclosed : IsClosed (G.edgeInterior e ↓∩ K) :=
    hc.preimage (continuous_inclusion (G.edgeInterior_subset_edge e))
  have hall := (G.edgeInterior_isConnected he).foo ⟨hclosed, ho⟩ ⟨p, hp, hpK⟩
  obtain ⟨C, hC, htrace⟩ := isClosed_induced_iff.mp hc
  have agree (x : e) : x.val ∈ C ↔ x.val ∈ K := Set.ext_iff.mp htrace x
  simp only [Subtype.forall] at agree
  intro x hx
  refine (agree x hx).mp (closure_minimal ?_ hC (G.edge_subset_closure_edgeInterior he hx))
  exact fun x hx ↦ agree x hx.1 |>.mpr (hall hx)

lemma edge_eq_inter_closure_edgeInterior_of_subset (he : e ∈ E(G)) (heS : e ⊆ S) (hSG : S ⊆ G) :
    S ∩ closure (G.edgeInterior e) = e :=
  (inter_subset_inter_left _ hSG).trans (G.edge_eq_inter_closure_edgeInterior he).subset |>.antisymm
    (fun _ hx ↦ ⟨heS hx, G.edge_subset_closure_edgeInterior he hx⟩)

lemma edge_isClosed_remainder (he : e ∈ E(G)) :
    IsClosed (G.carrier ↓∩ (G.carrier \ G.edgeInterior e)) := by
  convert (G.interior_isOpen he).isClosed_compl using 1
  ext x
  simp only [mem_preimage, mem_sdiff, x.property, true_and, mem_compl_iff]

lemma edge_inter_remainder (he : e ∈ E(G)) :
    e ∩ (G.carrier \ G.edgeInterior e) = G.edgeBoundary e := by
  rw [inter_sdiff_left_comm, sdiff_edgeInterior_eq_edgeBoundary, inter_eq_right]
  exact (G.edgeBoundary_subset_edge e).trans (G.edge_subset he)

lemma exists_edge_of_mem (hxG : x ∈ G.carrier) (hxV : x ∉ V(G)) :
    ∃ e ∈ E(G), x ∈ G.edgeInterior e := by
  refine ⟨_, G.componentClosure_mem_edgeSet hxG hxV, ?_⟩
  rw [edgeInterior_componentClosure]
  exact mem_connectedComponentIn ⟨hxG, hxV⟩

lemma finite_edges_meeting {K : Set X} (hK : IsCompact (G.carrier ↓∩ K)) (hV : Disjoint K V(G)) :
    {e ∈ E(G) | (e ∩ K).Nonempty}.Finite := by
  have : G.carrier ↓∩ K ⊆ ⋃ i : E(G), G.carrier ↓∩ G.edgeInterior ↑i := by
    rintro ⟨x, hxG⟩ hx
    simp only [mem_preimage, mem_iUnion] at hx ⊢
    obtain ⟨e, he, hxe⟩ := G.exists_edge_of_mem hxG (hV.notMem_of_mem_left hx)
    exact ⟨⟨e, he⟩, hxe⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun e : E(G) ↦ Subtype.val ⁻¹' G.edgeInterior e.val)
    (G.interior_isOpen ·.prop) this
  refine (s.finite_toSet.image Subtype.val).subset fun e ⟨he, x, hxe, hx⟩ ↦ ?_
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp (hs (a := ⟨x, G.edge_subset he hxe⟩) (by grind))
  exact ⟨f, hf, (G.edge_eq_of_mem_edgeInterior he f.2 ⟨hxe, hV.notMem_of_mem_left hx⟩ hxf).symm⟩

lemma carrier_eq_vertexSet_union_sUnion_edges (G : GraphLike X) : G.carrier = V(G) ∪ ⋃₀ E(G) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [mem_union, or_iff_not_imp_left]
    intro hxV
    obtain ⟨e, he, hxe⟩ := G.exists_edge_of_mem hx hxV
    exact mem_sUnion.mpr ⟨e, he, G.edgeInterior_subset_edge e hxe⟩
  rintro x (hx | hx)
  · exact G.subset hx
  obtain ⟨e, he, hxe⟩ := mem_sUnion.mp hx
  exact G.edge_subset he hxe

lemma isCompact_iff_vertexSet_isCompact (hE : E(G).Finite) :
    IsCompact G.carrier ↔ IsCompact V(G) := by
  refine ⟨fun hG ↦ ?_, fun hV ↦ ?_⟩
  · have := isCompact_iff_compactSpace.mp hG
    simpa only [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.mpr G.subset] using G.isClosed.isCompact.image continuous_subtypeVal
  rw [G.carrier_eq_vertexSet_union_sUnion_edges]
  exact hV.union (hE.isCompact_sUnion fun _ he ↦ G.edge_isCompact he)

lemma isCompact (G : GraphLike X) [G.Finite] : IsCompact G.carrier :=
  (G.isCompact_iff_vertexSet_isCompact Finite.edgeSet_finite).mpr Finite.vertexSet_finite.isCompact

lemma exists_edge_of_isConnected (hK : IsConnected K) (hsub : K ⊆ G.carrier \ V(G)) :
    ∃ e ∈ E(G), K ⊆ G.edgeInterior e := by
  obtain ⟨x, hx⟩ := hK.nonempty
  refine ⟨_, G.componentClosure_mem_edgeSet (hsub hx).left (hsub hx).right, ?_⟩
  rw [edgeInterior_componentClosure]
  exact hK.isPreconnected.subset_connectedComponentIn hx hsub

lemma exists_edge_of_isConnected_of_mem (hK : IsConnected K) (hKe : K ⊆ e) (he : e ∈ E(G))
    (hxy : x ≠ y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxK : x ∈ K) (hyK : y ∈ K) : K = e := by
  have hb : G.edgeBoundary e = {x, y} := eq_of_encard_le_two_of_mem_of_mem
    (G.edgeBoundary_encard_le_two he) ⟨hKe hxK, hx⟩ ⟨hKe hyK, hy⟩ hxy
  obtain ⟨γ, hinj, rfl⟩ := G.edge_path_range_injective he hb hxy
  let : T2Space ↥(range γ) := (IsEmbedding.inclusion (G.edge_subset he)).t2Space
  exact γ.eq_range_of_isConnected hinj hK hKe hxK hyK

lemma exists_edge_of_isConnected_of_mem_closure (hK : IsConnected K) (hsub : K ⊆ G.carrier \ V(G))
    (hxy : x ≠ y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxK : x ∈ closure K) (hyK : y ∈ closure K) :
    ∃ e ∈ E(G), K = G.edgeInterior e ∧ G.edgeBoundary e = {x, y} := by
  obtain ⟨e, he, hKe⟩ := G.exists_edge_of_isConnected hK hsub
  have hdj : Disjoint K V(G) := by grind
  have hb : G.edgeBoundary e = {x, y} := by
    refine eq_of_encard_le_two_of_mem_of_mem (G.edgeBoundary_encard_le_two he) ?_ ?_ hxy
    · exact ⟨G.edge_eq_inter_closure_edgeInterior he ▸ ⟨G.subset hx, closure_mono hKe hxK⟩, hx⟩
    exact ⟨G.edge_eq_inter_closure_edgeInterior he ▸ ⟨G.subset hy, closure_mono hKe hyK⟩, hy⟩
  obtain ⟨γ, hinj, rfl⟩ := G.edge_path_range_injective he hb hxy
  have hconn : IsConnected (K ∪ {x, y}) :=
    hK.subset_closure subset_union_left (union_subset subset_closure (pair_subset hxK hyK))
  have hsubrange : K ∪ {x, y} ⊆ range γ :=
    hb ▸ union_subset (hKe.trans (G.edgeInterior_subset_edge _)) (G.edgeBoundary_subset_edge _)
  refine ⟨_, he, ?_, hb⟩
  let : T2Space ↥(range γ) := (IsEmbedding.inclusion (G.edge_subset he)).t2Space
  rw [← γ.eq_range_of_isConnected hinj hconn hsubrange (by simp) (by simp), edgeInterior]
  simp only [union_sdiff_distrib, hx, insert_sdiff_of_mem, sdiff_le_iff, sup_sdiff_self,
    singleton_subset_iff, mem_union, hy, true_or, sup_of_le_left]
  exact hdj.sdiff_eq_left.symm

lemma finer.existsUnique_edge (hGH : G.finer H) (he : e ∈ E(H)) :
    ∃! f : Set X, f ∈ E(G) ∧ H.edgeInterior e ⊆ G.edgeInterior f ∧ e ⊆ f := by
  have h : H.edgeInterior e ⊆ G.carrier \ V(G) := by
    grw [hGH.carrier_eq, hGH.vertices_subset, subset_sdiff]
    exact ⟨H.edgeInterior_subset he, H.edgeInterior_disjoint_vertexSet e⟩
  obtain ⟨f, hf, hef⟩ := G.exists_edge_of_isConnected (H.edgeInterior_isConnected he) h
  refine ⟨f, ⟨hf, hef, fun z hz ↦ ?_⟩, fun g ⟨hg, heg, _⟩ ↦ ?_⟩
  · rw [← G.edge_eq_inter_closure_edgeInterior hf]
    exact ⟨hGH.carrier_eq.symm ▸ H.edge_subset he hz,
      closure_mono hef (H.edge_subset_closure_edgeInterior he hz)⟩
  obtain ⟨x, hx⟩ := H.edgeInterior_nonempty he
  exact G.edge_eq_of_mem_edgeInterior hg hf (heg hx) (hef hx)

lemma subset_compl_of_mem_faceSet (hF : F ∈ F(G)) : F ⊆ G.carrierᶜ := by
  obtain ⟨x, _, rfl⟩ := hF
  exact connectedComponentIn_subset _ _

lemma nonempty_of_mem_faceSet (hF : F ∈ F(G)) : F.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hF
  exact ⟨x, mem_connectedComponentIn hx⟩

lemma disjoint_carrier_of_mem_faceSet (hF : F ∈ F(G)) : Disjoint F G.carrier :=
  disjoint_left.mpr fun _ hx ↦ subset_compl_of_mem_faceSet hF hx

lemma eq_connectedComponentIn_of_mem_faceSet (hF : F ∈ F(G)) (hx : x ∈ F) :
    F = connectedComponentIn G.carrierᶜ x := by
  obtain ⟨y, _, rfl⟩ := hF
  exact connectedComponentIn_eq hx

lemma isConnected_of_mem_faceSet (hF : F ∈ F(G)) : IsConnected F := by
  obtain ⟨x, hx, rfl⟩ := hF
  exact isConnected_connectedComponentIn_iff.mpr hx

lemma mem_faceAt (hx : x ∉ G.carrier) : x ∈ G.faceAt x :=
  mem_connectedComponentIn hx

lemma mem_faceSet_of_mem_faceAt (hx : x ∉ G.carrier) : (G.faceAt x) ∈ F(G) := ⟨x, hx, rfl⟩

@[simp] lemma faceAt_eq_empty (hx : x ∈ G.carrier) : G.faceAt x = ∅ :=
  connectedComponentIn_eq_empty (not_not.mpr hx)

@[simp] lemma mem_iff_of_mem_faceSet (hF : F ∈ F(G)) (hx : x ∉ G.carrier) :
    x ∈ F ↔ G.faceAt x = F := by
  refine ⟨fun hxF ↦ (eq_connectedComponentIn_of_mem_faceSet hF hxF).symm, ?_⟩
  rintro rfl
  exact mem_faceAt hx

lemma isFace_of_frontier_subset (hK : IsOpen K) (hc : IsConnected K)
    (hd : Disjoint K G.carrier) (hf : frontier K ⊆ G.carrier) : K ∈ F(G) := by
  obtain ⟨a, ha⟩ := hc.nonempty
  exact ⟨a, hd.notMem_of_mem_left ha,
    (eq_connectedComponentIn_of_frontier_subset hK hc.isPreconnected hd hf ha).symm⟩

lemma isOpen_of_mem_faceSet [LocallyConnectedSpace X] (hF : F ∈ F(G)) (hG : IsClosed G.carrier) :
    IsOpen F := by
  obtain ⟨x, _, rfl⟩ := hF
  exact hG.isOpen_compl.connectedComponentIn

lemma frontier_subset_carrier_of_mem_faceSet [LocallyConnectedSpace X] (hF : F ∈ F(G))
    (hG : IsClosed G.carrier) : frontier F ⊆ G.carrier := by
  obtain ⟨x, _, rfl⟩ := hF
  exact hG.frontier_connectedComponentIn_compl_subset

section Map

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}
  (hf : IsEmbeddingOn f G.carrier)

@[simps (attr := grind =)]
noncomputable def map (G : GraphLike X) (f : X → Y) (hf : IsEmbeddingOn f G.carrier) :
    GraphLike Y where
  carrier := f '' G.carrier
  vertexSet := f '' G.vertexSet
  t2Space := hf.homeomorphImage.symm.isEmbedding.t2Space
  subset := image_mono G.subset
  isClosed := by
    rw [← hf.homeomorphImage.isClosed_preimage, hf.homeomorphImage_preimage_image G.subset]
    exact G.isClosed
  isTotallySeparated := by
    let h := hf.homeomorphImage
    rw [← hf.homeomorphImage_image G.subset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    obtain ⟨U, V, hU, hV, hxU, hyV, hcover, hdisj⟩ :=
      G.isTotallySeparated hx hy <| h.injective.ne_iff.mp hxy
    refine ⟨h '' U, h '' V, h.isOpenMap _ hU, h.isOpenMap _ hV, mem_image_of_mem h hxU,
      mem_image_of_mem h hyV, ?_, disjoint_image_of_injective h.injective hdisj⟩
    simpa only [image_union] using image_mono hcover
  interior_isOpen' := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpV⟩
    simpa only [← hf.injOn.image_sdiff_subset G.subset,
      ← hf.image_connectedComponentIn sdiff_subset hp, ← hf.homeomorphImage.isOpen_preimage,
      hf.homeomorphImage_preimage_image <| (connectedComponentIn_subset ..).trans sdiff_subset]
      using G.interior_isOpen' p (⟨hp, (hpV <| mem_image_of_mem f ·)⟩)
  exists_IsPrimitiveLink' := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpV⟩
    simp only [Subtype.exists, mem_image, exists_and_left, exists_prop, ↓existsAndEq, and_true,
      exists_exists_and_eq_and]
    rw [← hf.injOn.image_sdiff_subset G.subset,
      ← hf.image_relative_closure_connectedComponentIn sdiff_subset hp,
      ← hf.image_connectedComponentIn sdiff_subset hp]
    obtain ⟨x, y, hb, hl⟩ := G.exists_IsPrimitiveLink' p (⟨hp, (hpV <| mem_image_of_mem f ·)⟩)
    refine ⟨x, x.prop, y, ?_, y.prop, ?_⟩
    · rw [← (hf.injOn.mono inter_subset_left).image_sdiff_subset <| subset_inter
        ((connectedComponentIn_subset ..).trans sdiff_subset) subset_closure, hb, image_pair]
    exact hl.image (hf.continuousOn.mono inter_subset_left) <| hf.injOn.mono inter_subset_left

theorem map_image_relative_closure (hS : S ⊆ G.carrier) :
    (G.map f hf).carrier ∩ closure (f '' S) = f '' (G.carrier ∩ closure S) :=
  (hf.image_relative_closure hS).symm

@[simp, grind =] theorem map_edgeSet : E(G.map f hf) = image f '' E(G) := by
  have hcompl : f '' (G.carrier \ V(G)) = (G.map f hf).carrier \ V(G.map f hf) :=
    hf.injOn.image_sdiff_subset G.subset
  have hclosure {p : X} (hp : p ∈ G.carrier) : (G.map f hf).carrier ∩
    (closure <| connectedComponentIn ((G.map f hf).carrier \ V(G.map f hf)) <| f p) =
      f '' (G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) p)) :=
    hcompl ▸ (hf.image_relative_closure_connectedComponentIn sdiff_subset hp).symm
  ext d
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hpV⟩, rfl⟩
    exact ⟨_, G.componentClosure_mem_edgeSet hp (hpV <| mem_image_of_mem f ·), (hclosure hp).symm⟩
  rintro ⟨e, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨f p, hcompl.subset <| mem_image_of_mem f hp, hclosure hp.left⟩

@[simp] theorem mapEdge_interior (he : e ⊆ G.carrier) :
    (G.map f hf).edgeInterior (f '' e) = f '' G.edgeInterior e := by
  rw [edgeInterior, edgeInterior, map_vertexSet, (hf.injOn.mono he).image_sdiff,
    hf.injOn.image_inter he G.subset, sdiff_self_inter]

@[simp] theorem mapEdge_boundary (he : e ⊆ G.carrier) :
    (G.map f hf).edgeBoundary (f '' e) = f '' G.edgeBoundary e :=
  (hf.injOn.image_inter he G.subset).symm

omit hf in
@[simp] theorem map_id : G.map id (.id _) = G := by
  refine ext ?_ ?_ <;> simp

theorem map_comp {g : Y → Z} (hg : IsEmbeddingOn g (G.map f hf).carrier) :
    (G.map f hf).map g hg = G.map (g ∘ f) (hg.comp_image hf) := by
  refine ext ?_ ?_ <;> simp [image_image]

noncomputable def mapCarrierHomeomorph (G : GraphLike X) (f : X → Y)
    (hf : IsEmbeddingOn f G.carrier) : G.carrier ≃ₜ (G.map f hf).carrier := hf.homeomorphImage

@[simp] theorem mapCarrierHomeomorph_apply (x : G.carrier) :
    (G.mapCarrierHomeomorph f hf x).val = f x.val := rfl

theorem mapCarrierHomeomorph_symm_apply (y : (G.map f hf).carrier) :
    f ((G.mapCarrierHomeomorph f hf).symm y).val = y.val :=
  congrArg Subtype.val <| (G.mapCarrierHomeomorph f hf).apply_symm_apply y

@[simp] theorem mapCarrierHomeomorph_preimage_image (hS : S ⊆ G) :
    G.mapCarrierHomeomorph f hf ⁻¹' (G.map f hf).carrier ↓∩ f '' S = G.carrier ↓∩ S :=
  hf.homeomorphImage_preimage_image hS

@[simp] theorem mapCarrierHomeomorph_image (hS : S ⊆ G) :
    G.mapCarrierHomeomorph f hf '' G.carrier ↓∩ S = (G.map f hf).carrier ↓∩ f '' S :=
  hf.homeomorphImage_image hS

noncomputable def mapEdgeEquiv : ↥E(G) ≃ ↥E(G.map f hf) :=
  Equiv.ofBijective (fun e ↦ {
    val := f '' e.val
    property := by rw [map_edgeSet]; exact ⟨e.val, e.prop, rfl⟩ }) (by
    constructor
    · exact fun e d h ↦ Subtype.ext <| hf.injOn.image (G.edge_subset e.prop) (G.edge_subset d.prop)
      <| congrArg Subtype.val h
    rintro ⟨d, hd⟩
    rw [map_edgeSet] at hd
    obtain ⟨e, he, rfl⟩ := hd
    exact ⟨⟨e, he⟩, rfl⟩)

@[simp] theorem mapEdge_coe (e : E(G)) : (G.mapEdgeEquiv hf e).val = f '' e.val := rfl

theorem map_finite_iff : (G.map f hf).Finite ↔ G.Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.vertexSet_finite.image f, ?_⟩⟩
  · have : _root_.Finite E(G) := Finite.of_equiv ↥E(G.map f hf) (G.mapEdgeEquiv hf).symm
    exact ⟨h.vertexSet_finite.of_finite_image <| hf.injOn.mono G.subset, toFinite _⟩
  rw [map_edgeSet]
  exact h.edgeSet_finite.image _

end Map

end GraphLike
