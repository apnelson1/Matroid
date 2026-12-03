module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Matroid.GraphTheory.GraphTopology.Matroid
public import Matroid.MiniTauCeti.JCT.Topology.CrossesOnce
public import Matroid.MiniTauCeti.JCT.Topology.JordanCurve

import Mathlib.Geometry.Manifold.Instances.Sphere
import Matroid.ForMathlib.Topology.RegularOpen
import Matroid.MiniTauCeti.JCT.Topology.ArcComplement
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent
import Matroid.MiniTauCeti.JCT.Topology.Janiszewski
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Crossing
import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink.Surface
import Matroid.MiniTauCeti.JCT.Topology.SphereJordan

/-!
# Directed geometric duality

`Dual S T` carries the edge and face equivalences witnessing directed geometric duality.
Vertices of `T` correspond to the complementary faces of `S`. No reverse face condition is
imposed. The definition applies to infinite and disconnected graphlike spaces.
Existence of a directed geometric dual is expressed by `Nonempty (Dual S T)`.
-/

@[expose] public section

namespace GraphLike

open Set Function Topology Set.Notation

variable {X : Type*} [TopologicalSpace X] {S T : GraphLike X} {C U e f : Set X} {x y : X}
  {A : Set (Set X)} {x y : X}

/-- The edge and face equivalences witnessing that `T` is a directed geometric dual of `S`. -/
structure Dual (S T : GraphLike X) where
  edgeEquiv : E(S) ≃ E(T)
  faceEquiv : V(T) ≃ F(S)
  source_vertices_disjoint : Disjoint V(S) T
  face_mem (v : V(T)) : v.val ∈ (faceEquiv v).val
  matched_of_inter (e : E(S)) (f : E(T)) : ¬ Disjoint e.val f.val → edgeEquiv e = f
  crosses (e : E(S)) : CrossesOnce (edgeEquiv e).val e.val

namespace Dual

variable (D : Dual S T) {e : E(S)}

def edgePreimage (C : Set (Set X)) : Set (Set X) :=
  Subtype.val '' (D.edgeEquiv ⁻¹' (Subtype.val ⁻¹' C))

theorem mem_edgePreimage (C : Set (Set X)) (e : E(S)) :
    e.val ∈ edgePreimage D C ↔ (D.edgeEquiv e).val ∈ C :=
  Subtype.val_injective.mem_set_image

def edgeImage (B : Set (Set X)) : Set (Set X) :=
  Subtype.val '' (D.edgeEquiv '' (Subtype.val ⁻¹' B))

theorem mem_edgeImage (B : Set (Set X)) (e : E(S)) :
    (D.edgeEquiv e).val ∈ D.edgeImage B ↔ e.val ∈ B := by
  rw [edgeImage, Subtype.val_injective.mem_set_image, D.edgeEquiv.injective.mem_set_image]
  rfl

theorem edgePreimage_edgeImage (B : Set (Set X)) : D.edgePreimage (D.edgeImage B) = E(S) ∩ B := by
  rw [edgePreimage, edgeImage, Subtype.val_injective.preimage_image, Equiv.preimage_image,
    Subtype.image_preimage_val]

theorem edgeImage_edgePreimage (C : Set (Set X)) : D.edgeImage (D.edgePreimage C) = E(T) ∩ C := by
  rw [edgeImage, edgePreimage, Subtype.val_injective.preimage_image, Equiv.image_preimage,
    Subtype.image_preimage_val]

theorem edgePreimage_union (A B : Set (Set X)) :
    D.edgePreimage (A ∪ B) = D.edgePreimage A ∪ D.edgePreimage B := by
  simp only [edgePreimage, preimage_union, image_union]

theorem edgePreimage_compl (A : Set (Set X)) : D.edgePreimage Aᶜ = E(S) \ D.edgePreimage A := by
  simp only [edgePreimage, preimage_compl]
  exact Set.image_val_compl

theorem edgePreimage_singleton (f : E(T)) :
    D.edgePreimage {f.val} = {(D.edgeEquiv.symm f).val} := by
  rw [edgePreimage, show Subtype.val ⁻¹' {f.val} = ({f} : Set E(T)) from by grind,
    ← D.edgeEquiv.image_symm_eq_preimage, image_singleton, image_singleton]

include D

lemma target_vertices_disjoint : Disjoint V(T) S :=
  disjoint_left.mpr fun v hv ↦
    subset_compl_of_mem_faceSet (D.faceEquiv ⟨v, hv⟩).prop (D.face_mem ⟨v, hv⟩)

lemma not_disjoint_iff (e : E(S)) (f : E(T)) : ¬ Disjoint e.val f.val ↔ D.edgeEquiv e = f := by
  refine ⟨D.matched_of_inter e f, ?_⟩
  rintro rfl
  exact fun hd ↦ (D.crosses e).not_disjoint hd.symm

lemma disjoint_iff (e : E(S)) (f : E(T)) : Disjoint e.val f.val ↔ D.edgeEquiv e ≠ f := by
  simpa only [not_not] using (D.not_disjoint_iff e f).not

lemma inter_subset_inter_edgeInterior {e f : Set X} (he : e ∈ E(S)) (hf : f ∈ E(T)) :
    e ∩ f ⊆ S.edgeInterior e ∩ T.edgeInterior f :=
  fun _ hp ↦ ⟨⟨hp.left, D.source_vertices_disjoint.notMem_of_mem_right (T.edge_subset hf hp.right)⟩,
    ⟨hp.right, D.target_vertices_disjoint.notMem_of_mem_right (S.edge_subset he hp.left)⟩⟩

lemma carrier_inter_eq (e : E(S)) :
    S.carrier ∩ (D.edgeEquiv e).val = e.val ∩ (D.edgeEquiv e).val := by
  refine (inter_subset_inter_left _ (S.edge_subset e.prop)).antisymm' (fun p hp ↦ ?_)
  obtain ⟨g, hg, hpg⟩ := S.exists_edge_of_mem hp.left
    (D.source_vertices_disjoint.notMem_of_mem_right (T.edge_subset (D.edgeEquiv e).prop hp.right))
  obtain rfl : ⟨g, hg⟩ = e :=
    D.edgeEquiv.injective <| D.matched_of_inter ⟨g, hg⟩ (D.edgeEquiv e)
      (Set.not_disjoint_iff.mpr ⟨p, hpg.left, hp.right⟩)
  exact ⟨hpg.left, hp.right⟩

theorem edge_inter_target_eq (e : E(S)) : e.val ∩ T.carrier = e.val ∩ (D.edgeEquiv e).val := by
  refine (inter_subset_inter_right _ (T.edge_subset (D.edgeEquiv e).prop)).antisymm' fun p hp ↦ ?_
  obtain ⟨g, hg, hpg⟩ := T.exists_edge_of_mem hp.right
    (D.target_vertices_disjoint.notMem_of_mem_right (S.edge_subset e.prop hp.left))
  have heq := D.matched_of_inter e ⟨g, hg⟩ (Set.not_disjoint_iff.mpr ⟨p, hp.left, hpg.left⟩)
  exact ⟨hp.left, heq.symm ▸ hpg.left⟩

theorem crossesOnce_of_matched_subset (hc : CrossesOnce e.val (D.edgeEquiv e).val)
    (hsub : (D.edgeEquiv e).val ⊆ C) (hT : C ⊆ T.carrier) : CrossesOnce e.val C := by
  refine hc.congr_right ?_ fun p hp ↦ ?_
  · exact ((inter_subset_inter_right _ hT).trans (edge_inter_target_eq D e).subset).antisymm
      (inter_subset_inter_right _ hsub)
  filter_upwards [T.carrier_eventuallyEq_edge (D.edgeEquiv e).prop
    (D.inter_subset_inter_edgeInterior e.prop (D.edgeEquiv e).prop hp).right] with q hq
  exact ⟨fun h ↦ hsub h, fun h ↦ hq.mp (hT h)⟩

lemma crossesOnce_of_subset (heC : e.val ⊆ C) (hCS : C ⊆ S.carrier) :
    CrossesOnce (D.edgeEquiv e).val C := by
  refine (D.crosses e).congr_right ?_ fun p hp ↦ ?_
  · rw [inter_comm (D.edgeEquiv e).val C, inter_comm (D.edgeEquiv e).val e.val]
    exact (inter_subset_inter_left _ hCS |>.trans (D.carrier_inter_eq e).subset).antisymm
      (inter_subset_inter_left _ heC)
  filter_upwards [S.carrier_eventuallyEq_edge e.prop (D.inter_subset_inter_edgeInterior e.prop
    (D.edgeEquiv e).prop ⟨hp.right, hp.left⟩).left] with q hq
  exact ⟨(heC ·), (hq.mp <| hCS ·)⟩

lemma crossesOnce_carrier (e : E(S)) : CrossesOnce (D.edgeEquiv e).val S.carrier :=
  D.crossesOnce_of_subset (S.edge_subset e.prop) Subset.rfl

theorem endpoints_separated (hlink : T.IsLink (D.edgeEquiv e).val x y) (heU : e.val ⊆ frontier U)
    (hUS : frontier U ⊆ S.carrier)
    (hlocal : ∀ p ∈ (D.edgeEquiv e).val ∩ e.val, PreconnectedSidesAt U p) :
    x ∉ connectedComponentIn (frontier U)ᶜ y := by
  let : T2Space ↥(D.edgeEquiv e).val :=
    (Topology.IsEmbedding.inclusion (T.edge_subset (D.edgeEquiv e).prop)).t2Space
  refine (D.crossesOnce_of_subset heU hUS).not_mem_connectedComponentIn_compl
    hlink.isPrimitiveLink rfl ?_ ?_ fun p hp ↦ ?_
  · exact (D.target_vertices_disjoint.notMem_of_mem_left hlink.left_mem <| hUS ·)
  · exact (D.target_vertices_disjoint.notMem_of_mem_left hlink.right_mem <| hUS ·)
  have hp' : p ∈ e.val ∩ (D.edgeEquiv e).val := (D.carrier_inter_eq e) ▸ ⟨hUS hp.right, hp.left⟩
  exact hlocal p ⟨hp'.2, hp'.1⟩

@[simp] lemma faceEquiv_apply (v : V(T)) : (D.faceEquiv v).val = S.faceAt v.val :=
  (eq_connectedComponentIn_of_mem_faceSet (D.faceEquiv v).prop (D.face_mem v))

lemma faceEquiv_eq_iff (v : V(T)) (K : F(S)) : D.faceEquiv v = K ↔ v.val ∈ K.val := by
  rw [Subtype.ext_iff, faceEquiv_apply]
  exact (mem_iff_of_mem_faceSet K.prop (D.target_vertices_disjoint.notMem_of_mem_left v.prop)).symm

lemma faceEquiv_symm_mem (K : F(S)) : (D.faceEquiv.symm K).val ∈ K.val :=
  (D.faceEquiv_eq_iff (D.faceEquiv.symm K) K).mp (D.faceEquiv.apply_symm_apply K)

lemma existsUnique_vertex_mem_face (K : F(S)) : ∃! v : V(T), v.val ∈ K.val :=
  ⟨D.faceEquiv.symm K, D.faceEquiv_symm_mem K, fun v hv ↦ D.faceEquiv.injective
    <| ((D.faceEquiv_eq_iff v K).mpr hv).trans (D.faceEquiv.apply_symm_apply K).symm⟩

instance : Subsingleton (Dual S T) where
  allEq D D' := by
    have he : D.edgeEquiv = D'.edgeEquiv :=
      Equiv.ext fun e ↦
        (D'.matched_of_inter e (D.edgeEquiv e) fun hd ↦ (D.crosses e).not_disjoint hd.symm).symm
    have hf : D.faceEquiv = D'.faceEquiv :=
      Equiv.ext fun v ↦ Subtype.ext ((D.faceEquiv_apply v).trans (D'.faceEquiv_apply v).symm)
    cases D
    cases D'
    cases he
    cases hf
    rfl

noncomputable def ofExistsUnique (edgeEquiv : E(S) ≃ E(T))
    (source_vertices_disjoint : Disjoint V(S) T) (target_vertices_disjoint : Disjoint V(T) S)
    (matched_of_inter : ∀ (e : E(S)) (f : E(T)), ¬ Disjoint e.val f.val → edgeEquiv e = f)
    (crosses : ∀ e : E(S), CrossesOnce (edgeEquiv e).val e.val)
    (face_existsUnique : ∀ K : F(S), ∃! v : V(T), v.val ∈ K.val) : Dual S T where
  edgeEquiv := edgeEquiv
  faceEquiv := by
    refine Equiv.ofBijective (fun v ↦ ⟨S.faceAt v, mem_faceSet_of_mem_faceAt <|
      target_vertices_disjoint.notMem_of_mem_left v.prop⟩) ⟨fun v w hvw ↦ ?_, fun K ↦ ?_⟩
    · obtain ⟨u, -, hu⟩ := face_existsUnique ⟨S.faceAt v, mem_faceSet_of_mem_faceAt <|
        target_vertices_disjoint.notMem_of_mem_left v.prop⟩
      refine (hu v (mem_faceAt <| target_vertices_disjoint.notMem_of_mem_left v.prop)).trans
        (hu w ?_).symm
      simp only [Subtype.mk.injEq] at hvw ⊢
      exact hvw ▸ mem_faceAt (target_vertices_disjoint.notMem_of_mem_left w.prop)
    obtain ⟨v, hv, -⟩ := face_existsUnique K
    exact ⟨v, Subtype.ext <| (mem_iff_of_mem_faceSet K.prop
      (target_vertices_disjoint.notMem_of_mem_left v.prop)).mp hv⟩
  source_vertices_disjoint := source_vertices_disjoint
  face_mem v := mem_faceAt (target_vertices_disjoint.notMem_of_mem_left v.prop)
  matched_of_inter := matched_of_inter
  crosses := crosses

end Dual

variable (D : Dual S T) {e g : Set X} {p : X} {C : Set (Set X)}

section Surface

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [Fact (Module.finrank ℝ H = 2)]
  [T2Space X] [ChartedSpace H X] {U : Set X} (hreg : interior (closure U) = U)
  (hfront : frontier U ⊆ T.carrier)

include H hreg hfront in
private theorem frontier_sides_of_mem_edgeInterior (hg : g ∈ E(T)) (hp : p ∈ T.edgeInterior g)
    (hU : p ∈ frontier U) : frontier U =ᶠ[𝓝 p] g ∧ PreconnectedSidesAt U p := by
  obtain ⟨a, -, b, -, hb, hl⟩ := T.exists_IsPrimitiveLink hg
  have hn : p ∉ T.edgeBoundary g := fun h ↦ hp.2 h.2
  refine hl.frontier_eventuallyEq_and_preconnectedSidesAt H ⟨hp.1, hb ▸ hn⟩ hreg hU ?_
  filter_upwards [T.carrier_eventuallyEq_edge hg hp] with q hq hqU
  exact hq.mp (hfront hqU)

include H hreg hfront in
theorem edge_subset_frontier_iff_of_regularOpen (hg : g ∈ E(T)) :
    g ⊆ frontier U ↔ (frontier U ∩ T.edgeInterior g).Nonempty := by
  refine T.edge_subset_iff_inter_edgeInterior_nonempty hg
    (isClosed_frontier.preimage continuous_subtypeVal) ?_
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hgerm := (frontier_sides_of_mem_edgeInterior H hreg hfront hg z.prop hz).left
  exact Filter.mem_of_superset (continuous_subtypeVal.continuousAt.eventually hgerm)
    (fun q hq ↦ hq.mpr q.prop.left)

include H hreg hfront in
theorem coe_restrict_frontier_of_regularOpen : (T.restrict (frontier U) : Set X) = frontier U := by
  refine (T.restrict_subset (frontier U)).antisymm fun p hp ↦ ?_
  by_cases hv : p ∈ V(T)
  · exact Or.inl ⟨hp, hv⟩
  obtain ⟨g, hg, hi⟩ := T.exists_edge_of_mem (hfront hp) hv
  have hsub := (edge_subset_frontier_iff_of_regularOpen H hreg hfront hg).mpr ⟨p, hp, hi⟩
  exact edge_subset_restrict hg hsub hi.left

namespace Dual

include H in
theorem crosses_reverse (e : E(S)) : CrossesOnce e.val (D.edgeEquiv e).val := by
  obtain ⟨x, hx, y, hy, _, hL⟩ := S.exists_IsPrimitiveLink e.prop
  obtain ⟨a, ha, b, hb, _, hM⟩ := T.exists_IsPrimitiveLink (D.edgeEquiv e).prop
  have hs := D.source_vertices_disjoint.mono_right (T.edge_subset (D.edgeEquiv e).prop)
  have ht := D.target_vertices_disjoint.mono_right (S.edge_subset e.prop)
  exact (D.crosses e).symm_of_isPrimitiveLink H hL hM
    (hs.notMem_of_mem_left hx) (hs.notMem_of_mem_left hy)
    (ht.notMem_of_mem_left ha) (ht.notMem_of_mem_left hb)

omit [T2Space X] in include hfront in
private theorem mem_matched_edgeInterior_of_mem_frontier (e : E(S)) (hp : p ∈ e.val ∩ frontier U) :
    p ∈ T.edgeInterior (D.edgeEquiv e).val := by
  refine (D.inter_subset_inter_edgeInterior e.prop (D.edgeEquiv e).prop ?_).right
  rw [← edge_inter_target_eq D e]
  exact ⟨hp.left, hfront hp.right⟩

include H hreg hfront in
theorem edgeEquiv_subset_frontier_iff (e : E(S)) :
    (D.edgeEquiv e).val ⊆ frontier U ↔ (e.val ∩ frontier U).Nonempty := by
  refine ⟨?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨p, hf, he⟩ := (D.crosses e).inter_nonempty
    exact fun h ↦ ⟨p, he, h hf⟩
  exact (edge_subset_frontier_iff_of_regularOpen H hreg hfront (D.edgeEquiv e).prop).mpr
    ⟨p, hp.right, mem_matched_edgeInterior_of_mem_frontier D hfront e hp⟩

include D H hreg hfront in
theorem crossesOnce_frontier_iff (he : e ∈ E(S)) :
    CrossesOnce e (frontier U) ↔ (e ∩ frontier U).Nonempty :=
  ⟨CrossesOnce.inter_nonempty, fun hc ↦
    D.crossesOnce_of_matched_subset (D.crosses_reverse H ⟨e, he⟩)
      ((D.edgeEquiv_subset_frontier_iff H hreg hfront ⟨e, he⟩).mpr hc) hfront⟩

include H hreg hfront in
theorem mem_edgeCut_iff (e : E(S)) : e.val ∈ S.edgeCut U ↔ (D.edgeEquiv e).val ⊆ frontier U := by
  obtain ⟨x, hx, y, hy, hb, hl⟩ := S.exists_IsPrimitiveLink e.prop
  rw [GraphLike.mem_edgeCut_iff (show S.IsLink e.val x y from ⟨e.prop, hb⟩),
    edgeEquiv_subset_frontier_iff D H hreg hfront e]
  refine ⟨?_, fun h ↦ ?_⟩
  · contrapose!
    grind [hl.iff_mem_of_disjoint_frontier, disjoint_iff_inter_eq_empty]
  have hc := (D.crossesOnce_frontier_iff H hreg hfront e.prop).mpr h
  have hv := D.source_vertices_disjoint.mono_right hfront
  have diff := hc.not_iff_mem hl rfl (hv.notMem_of_mem_left hx) (hv.notMem_of_mem_left hy)
    fun p hp ↦ (frontier_sides_of_mem_edgeInterior H hreg hfront (D.edgeEquiv e).prop
      (D.mem_matched_edgeInterior_of_mem_frontier hfront e hp) hp.right).right
  grind

include H in
theorem edgeEquiv_mem_edgeCut_iff {U : Set X} (hreg : interior (closure U) = U)
    (hS : frontier U ⊆ S.carrier) (e : E(S)) :
    (D.edgeEquiv e).val ∈ T.edgeCut U ↔ e.val ⊆ frontier U := by
  obtain ⟨x, hx, y, hy, hb, hl⟩ := T.exists_IsPrimitiveLink (D.edgeEquiv e).prop
  have link : T.IsLink (D.edgeEquiv e).val x y := ⟨(D.edgeEquiv e).prop, hb⟩
  rw [GraphLike.mem_edgeCut_iff link]
  constructor
  · intro h
    by_contra hn
    have hd : Disjoint (D.edgeEquiv e).val (frontier U) := by
      refine disjoint_left.mpr fun p hp hF ↦ hn ?_
      have hi := (D.carrier_inter_eq e).subset ⟨hS hF, hp⟩
      exact (edge_subset_frontier_iff_of_regularOpen H hreg hS e.prop).mpr
        ⟨p, hF, (D.inter_subset_inter_edgeInterior e.prop (D.edgeEquiv e).prop hi).1⟩
    have := hl.iff_mem_of_disjoint_frontier hd
    grind
  · intro he
    have hc := D.crossesOnce_of_subset he hS
    have hv := D.target_vertices_disjoint.mono_right hS
    have diff := hc.not_iff_mem hl rfl (hv.notMem_of_mem_left hx) (hv.notMem_of_mem_left hy)
      fun p hp ↦ (frontier_sides_of_mem_edgeInterior H hreg hS e.prop
        (D.inter_subset_inter_edgeInterior e.prop (D.edgeEquiv e).prop
        ((D.carrier_inter_eq e).subset ⟨hS hp.right, hp.left⟩)).1 hp.right).right
    grind

include H hfront in
theorem mem_edgeCut_iff_subset_frontier_interior_closure (e : E(S)) :
    e.val ∈ S.edgeCut U ↔ (D.edgeEquiv e).val ⊆ frontier (interior (closure U)) := by
  rw [edgeCut_eq_of_disjoint_frontier (D.source_vertices_disjoint.mono_right hfront)
    (interior_mono subset_closure) interior_subset]
  exact D.mem_edgeCut_iff H interior_closure_idem
    (frontier_interior_subset.trans (frontier_closure_subset.trans hfront)) e

include H hreg hfront

theorem edgeCut_eq_preimage_of_frontier_subset : S.edgeCut U = D.edgePreimage (𝒫 (frontier U)) := by
  rw [← inter_eq_right.mpr (S.edgeCut_subset U), ← Subtype.image_preimage_val]
  congr 1
  ext e
  exact mem_edgeCut_iff D H hreg hfront e

theorem isEdgeCut_preimage_of_frontier_subset : S.IsEdgeCut (D.edgePreimage (𝒫 (frontier U))) :=
  edgeCut_eq_preimage_of_frontier_subset D H hreg hfront ▸
    S.isEdgeCut_edgeCut_of_disjoint_frontier (D.source_vertices_disjoint.mono_right hfront)

end Dual

end Surface

namespace Dual

def faceRegion (U : Set X) : Set X :=
  interior (closure (⋃ v : V(T), ⋃ (_ : v.val ∈ U), (D.faceEquiv v).val))

theorem interior_closure_faceRegion (U : Set X) :
    interior (closure (D.faceRegion U)) = D.faceRegion U := interior_closure_idem

section Faces

variable [LocallyConnectedSpace X] (hS : IsClosed S.carrier) {U : Set X}

include hS

private theorem face_subset_region_or_exterior (v : V(T)) :
    (v.val ∈ U → (D.faceEquiv v).val ⊆ D.faceRegion U) ∧
    (v.val ∉ U → (D.faceEquiv v).val ⊆ interior (D.faceRegion U)ᶜ) := by
  let W := ⋃ w : V(T), ⋃ (_ : w.val ∈ U), (D.faceEquiv w).val
  have ho := isOpen_of_mem_faceSet (D.faceEquiv v).property hS
  refine ⟨fun hv ↦ ?_, fun hv ↦ interior_maximal (fun p hp hR ↦ ?_) ho⟩
  · exact interior_maximal (fun p hp ↦ subset_closure (mem_iUnion₂.mpr ⟨v, hv, hp⟩)) ho
  have hpW : p ∈ closure W := interior_subset hR
  obtain ⟨q, hqv, hqW⟩ := mem_closure_iff_nhds.mp hpW _ (ho.mem_nhds hp)
  obtain ⟨w, hw, hqw⟩ := mem_iUnion₂.mp hqW
  have heq : D.faceEquiv v = D.faceEquiv w :=
    Subtype.ext ((eq_connectedComponentIn_of_mem_faceSet (D.faceEquiv v).2 hqv).trans
    (eq_connectedComponentIn_of_mem_faceSet (D.faceEquiv w).2 hqw).symm)
  exact hv (D.faceEquiv.injective heq ▸ hw)

theorem mem_faceRegion_iff {x : X} (hv : x ∈ V(T)) : x ∈ D.faceRegion U ↔ x ∈ U := by
  have h := D.face_subset_region_or_exterior (U := U) hS ⟨x, hv⟩
  have hx := D.face_mem ⟨x, hv⟩
  exact ⟨fun hr ↦ by_contra fun hn ↦ interior_subset (h.2 hn hx) hr, fun hu ↦ h.1 hu hx⟩

theorem frontier_faceRegion_subset_carrier (U : Set X) : frontier (D.faceRegion U) ⊆ S.carrier := by
  intro p hp
  by_contra hn
  let F : F(S) := ⟨S.faceAt p, mem_faceSet_of_mem_faceAt hn⟩
  let v := D.faceEquiv.symm F
  have hF : p ∈ (D.faceEquiv v).val := by simpa [v, F] using (mem_faceAt hn)
  have h := D.face_subset_region_or_exterior (U := U) hS v
  by_cases hv : v.val ∈ U
  · exact (disjoint_frontier_iff_isOpen.mpr isOpen_interior).notMem_of_mem_left hp (h.1 hv hF)
  exact (interior_compl (s := D.faceRegion U) ▸ h.2 hv hF) (frontier_subset_closure hp)

end Faces

theorem edgePreimage_edgeCut_eq_restrict_frontier (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Fact (Module.finrank ℝ H = 2)] [T2Space X] [ChartedSpace H X]
    (hS : IsClosed S.carrier) (U : Set X) :
    D.edgePreimage (T.edgeCut U) = E(S.restrict (frontier (D.faceRegion U))) := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  rw [restrict_edgeSet, ← GraphLike.edgeCut_congr (fun _ hv ↦ D.mem_faceRegion_iff (U := U) hS hv)]
  ext e
  refine ⟨?_, fun ⟨he, hsub⟩ ↦ ?_⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨a.2, (D.edgeEquiv_mem_edgeCut_iff H (D.interior_closure_faceRegion U)
      (D.frontier_faceRegion_subset_carrier hS U) a).1 h⟩
  let a : E(S) := ⟨e, he⟩
  exact (D.mem_edgePreimage _ a).2 ((D.edgeEquiv_mem_edgeCut_iff H
    (D.interior_closure_faceRegion U) (D.frontier_faceRegion_subset_carrier hS U) a).2 hsub)

variable {J : Set X}

theorem edgePreimage_restrict_edgeSet (A : Set X) :
    D.edgePreimage E(T.restrict A) = D.edgePreimage (𝒫 A) := by
  rw [restrict_edgeSet]
  refine congrArg (Subtype.val '' ·) ?_
  ext e
  exact ⟨And.right, fun h ↦ ⟨(D.edgeEquiv e).2, h⟩⟩

theorem isEdgeCut_preimage_of_isCompact_isCircuit_sphere
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hJT : J ⊆ T.carrier) (hJ : IsCircuit J) (hc : IsCompact J) :
    S.IsEdgeCut (D.edgePreimage (𝒫 J)) := by
  obtain ⟨g⟩ := hX
  let : T2Space X := g.isEmbedding.t2Space
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X := g.symm.chartedSpace
  obtain ⟨U, V, hU, hV, -, -, hd, -, hf, hg⟩ := hJ.exists_sides_sphere hc ⟨g⟩
  have hreg := hU.interior_closure_eq_of_frontier_subset_closure hV hd
    ((hf.trans hg.symm).subset.trans frontier_subset_closure)
  simpa only [hf] using
    isEdgeCut_preimage_of_frontier_subset D (EuclideanSpace ℝ (Fin 2)) hreg (hf ▸ hJT)

section Plane

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fact (Module.finrank ℝ P = 2)]
  {S T : GraphLike P} (D : Dual S T) {J : Set P}

theorem edgeCut_inside_eq_preimage (hJT : J ⊆ T.carrier) (hJ : IsCircuit J) (hc : IsCompact J) :
    S.edgeCut (hJ.inside hc) = D.edgePreimage (𝒫 J) := by
  have hreg := (hJ.inside_isOpen hc).interior_closure_eq_of_frontier_subset_closure
    (hJ.outside_isOpen hc) (hJ.inside_disjoint_outside hc)
    (by rw [hJ.frontier_inside hc, hJ.closure_outside hc]; exact subset_union_right)
  simpa only [hJ.frontier_inside hc] using
    edgeCut_eq_preimage_of_frontier_subset D P hreg ((hJ.frontier_inside hc).symm ▸ hJT)

theorem isEdgeCut_preimage_of_isCompact_isCircuit_plane (hJT : J ⊆ T.carrier) (hJ : IsCircuit J)
    (hc : IsCompact J) : S.IsEdgeCut (D.edgePreimage (𝒫 J)) :=
  edgeCut_inside_eq_preimage D hJT hJ hc ▸ S.isEdgeCut_edgeCut_of_disjoint_frontier
    (D.source_vertices_disjoint.mono_right ((hJ.frontier_inside hc).symm ▸ hJT))

end Plane

private theorem isEdgeCut_preimage_cycle_of_circuit
    (h : ∀ {J}, J ⊆ T.carrier → IsCircuit J → IsCompact J → S.IsEdgeCut (D.edgePreimage (𝒫 J)))
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) := by
  obtain ⟨J, hJT, hJ, rfl⟩ := isCircuitSet_of_toGraph_isCycleSet hC
  rw [← T.restrict_edgeSet J, D.edgePreimage_restrict_edgeSet]
  exact h hJT hJ (T.isCompact_of_isCircuit_of_finite_edges hJ hJT hC.finite)

theorem isEdgeCut_preimage_of_isCycleSet_sphere
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) :=
  isEdgeCut_preimage_cycle_of_circuit D (isEdgeCut_preimage_of_isCompact_isCircuit_sphere D hX) hC

theorem isEdgeCut_preimage_of_isCycleSet_plane {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fact (Module.finrank ℝ P = 2)] {S T : GraphLike P} (D : Dual S T) {C : Set (Set P)}
    (hC : T.toGraph.IsCycleSet C) : S.IsEdgeCut (D.edgePreimage C) :=
  isEdgeCut_preimage_cycle_of_circuit D (isEdgeCut_preimage_of_isCompact_isCircuit_plane D) hC

theorem connectedComponentIn_eq_of_deleteEdges_connBetween
    (hxy : (T.toGraph.deleteEdges C).ConnBetween x y) :
    connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage C)ᶜ x =
      connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage C)ᶜ y := by
  obtain ⟨w, hw, rfl, rfl⟩ := hxy
  induction hw with
  | nil => rfl
  | @cons x f w hw hl ih =>
    rw [Graph.deleteEdges_isLink] at hl
    obtain ⟨hl, hf⟩ := hl
    have link : T.IsLink f x w.first := hl
    have hsub : f ⊆ (V(S) ∪ ⋃₀ D.edgePreimage C)ᶜ := by
      rintro p hp (hv | hE)
      · exact D.source_vertices_disjoint.notMem_of_mem_left hv (T.edge_subset link.edge_mem hp)
      obtain ⟨_, ⟨e, he, rfl⟩, hpe⟩ := mem_sUnion.mp hE
      have heq := D.matched_of_inter e ⟨f, link.edge_mem⟩ (Set.not_disjoint_iff.mpr ⟨p, hpe, hp⟩)
      have ha : (D.edgeEquiv e).val ∈ C := he
      rw [heq] at ha
      exact hf ha
    exact (connectedComponentIn_eq (link.isPrimitiveLink.isConnected.isPreconnected
      |>.subset_connectedComponentIn link.isPrimitiveLink.left_mem hsub
        link.isPrimitiveLink.right_mem)).trans ih

theorem deleteEdges_connBetween_iff (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fact (Module.finrank ℝ H = 2)] [T2Space X] [ChartedSpace H X] (hS : IsClosed S.carrier)
    (A : Set (Set X)) (hx : x ∈ V(T)) (hy : y ∈ V(T)) :
    (T.toGraph.deleteEdges A).ConnBetween x y ↔
      connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage A)ᶜ x =
        connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage A)ᶜ y := by
  refine ⟨D.connectedComponentIn_eq_of_deleteEdges_connBetween, fun heq ↦ ?_⟩
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  let G := T.toGraph.deleteEdges A
  let U := {z | G.ConnBetween x z}
  let R := D.faceRegion U
  have hf := D.frontier_faceRegion_subset_carrier hS U
  have hcut : T.edgeCut U ⊆ A := by
    rintro f ⟨u, v, hl, hu, hv⟩
    by_contra hn
    have hlink : G.IsLink f u v := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨hl, hn⟩
    exact hv ((hu : G.ConnBetween x u).trans hlink.connBetween)
  have hret : frontier R ⊆ V(S) ∪ ⋃₀ D.edgePreimage A := by
    conv_lhs => rw [← coe_restrict_frontier_of_regularOpen H (D.interior_closure_faceRegion U) hf,
      (S.restrict _).carrier_eq_vertexSet_union_sUnion_edges, restrict_vertexSet,
      ← D.edgePreimage_edgeCut_eq_restrict_frontier H hS U]
    exact union_subset_union inter_subset_right (sUnion_mono (image_mono (preimage_mono
      (preimage_mono hcut))))
  have hout {z} (hz : z ∈ V(T)) : z ∉ V(S) ∪ ⋃₀ D.edgePreimage A := by
    have hedges : D.edgePreimage A ⊆ E(S) := Subtype.coe_image_subset _ _
    have hsub := union_subset S.subset (sUnion_subset fun e (he : e ∈ D.edgePreimage A) ↦
      S.edge_subset (hedges he))
    exact fun h ↦ D.target_vertices_disjoint.notMem_of_mem_left hz (hsub h)
  have hRx : x ∈ R := (D.mem_faceRegion_iff hS hx).2
    (Graph.ConnBetween.refl (G := G) hx)
  have hc : IsPreconnected (connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage A)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have hd : Disjoint (connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage A)ᶜ x) (frontier R) :=
    disjoint_left.mpr fun p hp hF ↦ connectedComponentIn_subset _ _ hp (hret hF)
  have hyC : y ∈ connectedComponentIn (V(S) ∪ ⋃₀ D.edgePreimage A)ᶜ x :=
    heq ▸ mem_connectedComponentIn (hout hy)
  rcases hc.disjoint_frontier_iff.mp hd with hin | hex
  · exact (D.mem_faceRegion_iff hS hy).1 (interior_subset (hin hyC))
  · exact (interior_subset (hex (mem_connectedComponentIn (hout hx))) hRx).elim

include D in
private theorem exists_pole [T2Space X] (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fact (Module.finrank ℝ H = 2)] [ChartedSpace H X] (hc : IsClosed S.carrier)
    {f : Set X} {x y : X} (ht : T.IsLink f x y) : ∃ p, p ∉ S.carrier ∧ p ∉ f := by
  have hx := D.target_vertices_disjoint.notMem_of_mem_left ht.left_mem
  obtain ⟨q, hqS, hq⟩ := mem_closure_iff_nhds.mp
    (T.edge_subset_closure_edgeInterior ht.edge_mem ht.isPrimitiveLink.left_mem)
    _ (hc.isOpen_compl.mem_nhds hx)
  have hqi : q ∈ f \ {x, y} := ⟨hq.1, fun h ↦ hq.2 ((ht.boundary_eq ▸ h : q ∈ T.edgeBoundary f).2)⟩
  obtain ⟨W, A, _, _, _, hWS, _, _, hA, _, _, heq, _⟩ :=
    ht.isPrimitiveLink.exists_local_partition_surface H hqi (hc.isOpen_compl.mem_nhds hqS)
  obtain ⟨p, hp⟩ := hA.nonempty
  have hw := heq.ge (Or.inl hp)
  exact ⟨p, hWS hw.1, hw.2⟩

private theorem mem_compl_attachment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fact (Module.finrank ℝ P = 2)] {K L A : Set P} {a b x y : P}
    (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L)
    (ha : IsPrimitiveLink A a b) (hAK : A ∩ K = {a}) (hAL : A ∩ L = {b})
    (hx : x ∉ A) (hy : y ∉ A) (hxy : y ∈ connectedComponentIn (K ∪ L)ᶜ x) :
    y ∈ connectedComponentIn (K ∪ L ∪ A)ᶜ x := by
  have hne : a ≠ b := fun h ↦ hd.notMem_of_mem_left (hAK.ge (mem_singleton a)).2
    (h ▸ (hAL.ge (mem_singleton b)).2)
  have hc := ha.isPathConnected_compl hne
  have h1 := (hK.mem_connectedComponentIn_compl_union_iff ha.isCompact
    (by rw [inter_comm, hAK]; exact isPreconnected_singleton) (x := x) (y := y)).2
    ⟨connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_left) hxy,
      hc.isConnected.isPreconnected.subset_connectedComponentIn hx Subset.rfl hy⟩
  rw [union_right_comm]
  exact ((hK.union ha.isCompact).mem_connectedComponentIn_compl_union_iff hL
    (by rw [union_inter_distrib_right, hd.inter_eq, hAL, empty_union]
        exact isPreconnected_singleton)).2
    ⟨h1, connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_right) hxy⟩

theorem endpoints_mem_connectedComponentIn_compl_sphere
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hc : IsCompact S.carrier) {B : Set (Set X)} (hB : S.IsEdgeCut B)
    {e : E(S)} (he : e.val ∈ B) {x y : X} (ht : T.IsLink (D.edgeEquiv e).val x y) :
    y ∈ connectedComponentIn (V(S) ∪ ⋃₀ (E(S) \ B) ∪ e.val)ᶜ x := by
  obtain ⟨g⟩ := hX
  let P := EuclideanSpace ℝ (Fin 2)
  let : Fact (Module.finrank ℝ P = 2) := ⟨by simp [P]⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let : T2Space X := g.isEmbedding.t2Space
  let : ChartedSpace P X := g.symm.chartedSpace
  obtain ⟨p, hpS, hpf⟩ := D.exists_pole P hc.isClosed ht
  let c := g.transOpenPartialHomeomorph (stereographic' 2 (g p))
  have hs : c.source = {p}ᶜ := by ext z; simp [c]
  have htarg : c.target = univ := stereographic'_target _
  have hS : S.carrier ⊆ c.source := by rw [hs]; exact fun z hz h ↦ hpS (h ▸ hz)
  have hf : (D.edgeEquiv e).val ⊆ c.source := by rw [hs]; exact fun z hz h ↦ hpf (h ▸ hz)
  obtain ⟨K, L, hK, hL, hd, hKL, hends⟩ := hB.exists_compact_partition hc
  obtain ⟨a, b, hl, hAK, hAL⟩ := hends _ he
  have hsub : K ∪ L ⊆ S.carrier := by
    rw [hKL]
    exact union_subset S.subset (sUnion_subset fun _ he ↦ S.edge_subset he.1)
  have hks := (subset_union_left (s := K) (t := L)).trans (hsub.trans hS)
  have hls := (subset_union_right (s := K) (t := L)).trans (hsub.trans hS)
  have hes := (S.edge_subset e.2).trans hS
  have avoid : Disjoint (D.edgeEquiv e).val (K ∪ L) := by
    refine disjoint_left.mpr fun z hz hzKL ↦ ?_
    have hi := (D.inter_subset_inter_edgeInterior e.prop (D.edgeEquiv e).prop
      ((D.carrier_inter_eq e).le ⟨hsub hzKL, hz⟩)).1
    rcases hKL.le hzKL with hv | hE
    · exact hi.2 hv
    obtain ⟨f, hfb, hzf⟩ := mem_sUnion.mp hE
    exact hfb.2 ((S.edge_eq_of_mem_edgeInterior e.2 hfb.1 hi ⟨hzf, hi.2⟩) ▸ he)
  have avoid' := avoid.image c.injOn hf (hsub.trans hS)
  rw [image_union] at avoid'
  have hxy : c y ∈ connectedComponentIn (c '' K ∪ c '' L)ᶜ (c x) :=
    (ht.isPrimitiveLink.isConnected.isPreconnected.image _ (c.continuousOn.mono hf))
      |>.subset_connectedComponentIn (mem_image_of_mem _ ht.isPrimitiveLink.left_mem)
        (fun _ hz ↦ avoid'.notMem_of_mem_left hz) (mem_image_of_mem _ ht.isPrimitiveLink.right_mem)
  have outside {z} (hz : z ∈ V(T)) (hzs : z ∈ c.source) : c z ∉ c '' e.val := by
    rintro ⟨w, hw, hwz⟩
    exact D.target_vertices_disjoint.notMem_of_mem_left hz
      (c.injOn (hes hw) hzs hwz ▸ S.edge_subset e.2 hw)
  have hxs := hf ht.isPrimitiveLink.left_mem
  have hys := hf ht.isPrimitiveLink.right_mem
  have hconn := mem_compl_attachment (hK.image_of_continuousOn (c.continuousOn.mono hks))
    (hL.image_of_continuousOn (c.continuousOn.mono hls)) (hd.image c.injOn hks hls)
    (hl.isPrimitiveLink.image (c.continuousOn.mono hes) (c.injOn.mono hes))
    (by rw [← c.injOn.image_inter hes hks, hAK, image_singleton])
    (by rw [← c.injOn.image_inter hes hls, hAL, image_singleton])
    (outside ht.left_mem hxs) (outside ht.right_mem hys) hxy
  rw [← image_union, ← image_union] at hconn
  let F := K ∪ L ∪ e.val
  have hback : c.symm '' (c '' F)ᶜ ⊆ Fᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hm
    exact hz ⟨_, hm, c.right_inv (htarg ▸ mem_univ z)⟩
  have hcont := c.symm.continuousOn.mono (show (c '' F)ᶜ ⊆ c.target by simp [htarg])
  have h := connectedComponentIn_mono _ hback (hcont.image_connectedComponentIn_subset
    (a := c x) (connectedComponentIn_nonempty_iff.1 ⟨_, hconn⟩)
    (mem_image_of_mem _ hconn))
  simpa only [c.left_inv hxs, c.left_inv hys, F, hKL] using h

variable {B C : Set (Set X)}

open scoped Graph

section Sphere

variable (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hc : IsCompact S.carrier)

include hX hc

theorem cyclic_edgeImage_of_isEdgeCut (hB : S.IsEdgeCut B) :
    T.finiteCycleMatroid.Cyclic (D.edgeImage B) := by
  rw [Matroid.cyclic_iff_forall_exists]
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨g⟩ := hX
  let P := EuclideanSpace ℝ (Fin 2)
  let : Fact (Module.finrank ℝ P = 2) := ⟨by simp [P]⟩
  let : T2Space X := g.isEmbedding.t2Space
  let : ChartedSpace P X := g.symm.chartedSpace
  let f := (D.edgeEquiv e).val
  let F := D.edgeImage B
  have hf : f ∈ F := (D.mem_edgeImage B e).2 he
  obtain ⟨x, hx, y, hy, hb, _⟩ := T.exists_IsPrimitiveLink (D.edgeEquiv e).2
  have ht : T.IsLink f x y := ⟨(D.edgeEquiv e).2, hb⟩
  have hdel : D.edgePreimage (Fᶜ ∪ {f}) = (E(S) \ B) ∪ {e.val} := by
    dsimp only [F, f]
    rw [D.edgePreimage_union, D.edgePreimage_compl, D.edgePreimage_singleton (D.edgeEquiv e),
      Equiv.symm_apply_apply, D.edgePreimage_edgeImage, inter_eq_right.mpr hB.subset]
  have hconn := (D.deleteEdges_connBetween_iff P hc.isClosed (Fᶜ ∪ {f}) hx hy).2 (by
    rw [hdel, sUnion_union, sUnion_singleton, ← union_assoc]
    exact connectedComponentIn_eq
      (D.endpoints_mem_connectedComponentIn_compl_sphere ⟨g⟩ hc hB he ht))
  have hset : E(T.toGraph) \ (Fᶜ ∪ {f}) = F \ {f} := by
    have hground : F ⊆ E(T.toGraph) := Subtype.coe_image_subset _ _
    ext u
    simp only [mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hground h.1, h⟩⟩
  rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, hset, ← Graph.restrict_deleteEdges] at hconn
  have hl : (T.toGraph ↾ F).IsLink f x y := ⟨hf, ht⟩
  obtain ⟨w, hw, hfw⟩ := Graph.exists_isCyclicWalk_of_not_isBridge hl.edge_mem
    (fun hb ↦ (hl.isBridge_iff_not_connBetween.mp hb) hconn)
  have hcycle := (Graph.restrict_isCycleSet_iff _).mp hw.isCycleSet_edgeSet
  exact ⟨_, hcycle.2, finiteCycleMatroid_isCircuit.2 hcycle.1, hfw⟩

private theorem isCycleSet_edgeImage_of_isBond (hB : S.IsBond B) :
    T.toGraph.IsCycleSet (D.edgeImage B) := by
  obtain ⟨e, he⟩ := hB.nonempty
  let a : E(S) := ⟨e, hB.isEdgeCut.subset he⟩
  obtain ⟨C, hCB, hC, ha⟩ := (D.cyclic_edgeImage_of_isEdgeCut hX hc hB.isEdgeCut).exists_of_mem
    ((D.mem_edgeImage B a).2 he)
  have hcut := D.isEdgeCut_preimage_of_isCycleSet_sphere hX (finiteCycleMatroid_isCircuit.1 hC)
  have hsub : D.edgePreimage C ⊆ B := by
    rintro _ ⟨u, hu, rfl⟩
    exact (D.mem_edgeImage B u).1 (hCB hu)
  have heq := hB.eq_of_subset hcut ⟨e, (D.mem_edgePreimage C a).2 ha⟩ hsub
  have hground : C ⊆ E(T) := hC.subset_ground
  rw [← heq, D.edgeImage_edgePreimage, inter_eq_right.mpr hground]
  exact finiteCycleMatroid_isCircuit.1 hC

theorem isBond_iff_isCycleSet_edgeImage (hB : B ⊆ E(S)) :
    S.IsBond B ↔ T.toGraph.IsCycleSet (D.edgeImage B) := by
  refine ⟨D.isCycleSet_edgeImage_of_isBond hX hc, fun hcycle ↦ ?_⟩
  have hC := finiteCycleMatroid_isCircuit.2 hcycle
  have hcut := D.isEdgeCut_preimage_of_isCycleSet_sphere hX hcycle
  rw [D.edgePreimage_edgeImage, inter_eq_right.mpr hB] at hcut
  obtain ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩⟩ := hC.nonempty
  obtain ⟨A, hAB, hA, _⟩ := hcut.exists_bond_subset_mem (hcut.finite hc) he
  have hAC := finiteCycleMatroid_isCircuit.2 (D.isCycleSet_edgeImage_of_isBond hX hc hA)
  have heq := hAC.eq_of_subset_isCircuit hC (image_mono (image_mono (preimage_mono hAB)))
  have hABeq := congrArg D.edgePreimage heq
  rw [D.edgePreimage_edgeImage, D.edgePreimage_edgeImage, inter_eq_right.mpr hA.isEdgeCut.subset,
    inter_eq_right.mpr hB] at hABeq
  exact hABeq ▸ hA

end Sphere

noncomputable def finiteBondIso
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hc : IsCompact S.carrier) : S.finiteBondMatroid ≂ T.finiteCycleMatroid :=
  Matroid.Iso.ofForallIsCircuit D.edgeEquiv fun B ↦ by
    change Set E(S) at B
    change S.finiteBondMatroid.IsCircuit (Subtype.val '' B) ↔
      T.finiteCycleMatroid.IsCircuit (Subtype.val '' (D.edgeEquiv '' B))
    rw [finiteBondMatroid_isCircuit, finiteCycleMatroid_isCircuit,
      and_iff_left_of_imp (fun hb ↦ hb.finite hc)]
    have h := D.isBond_iff_isCycleSet_edgeImage hX hc (Subtype.coe_image_subset E(S) B)
    rwa [edgeImage, Subtype.val_injective.preimage_image] at h

@[simp] theorem finiteBondIso_toEquiv
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hc : IsCompact S.carrier) : (D.finiteBondIso hX hc).toEquiv = D.edgeEquiv := rfl

end GraphLike.Dual
