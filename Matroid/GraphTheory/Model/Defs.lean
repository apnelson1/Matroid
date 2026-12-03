module

public import Matroid.GraphTheory.HypergraphLike.Hom
public import Matroid.GraphTheory.HypergraphLike.Subgraph
public import Matroid.GraphTheory.HypergraphLike.Compatibility

open Set Function HypergraphLike Set.Notation

public section

structure GraphModel (ν ι ε : Type*) where
  /-- The set of vertices present in a graph-like structure. -/
  verts : Set ν
  /-- The set of edges present in a graph-like structure. -/
  edges : Set ε
  /-- The set of incidences used by a graph-like structure. -/
  incs : Set ι
  /-- Assigns an edge in `edges` to each incidence in `incs`, without a nonemptiness assumption.
  Prefer `HypergraphLike.edgeMap` which is a map from arbitrary incidence labels to edge labels. -/
  edgeMap' (i : incs) : edges
  /-- Assigns a vertex in `verts` to each incidence in `incs`, with no nonemptiness assumption.
  Prefer `HypergraphLike.attach` which is a map from arbitrary incidence labels to vertex labels. -/
  attach' (i : incs) : verts
  /-- The predicate whether an incidence is a source. -/
  IsSource (i : ι) : Prop
  /-- The predicate whether an incidence is a target. -/
  IsTarget (i : ι) : Prop
  /-- An incidence is used exactly when it is a source or target. -/
  mem_incs_iff' ⦃i⦄ : i ∈ incs ↔ IsSource i ∨ IsTarget i

variable {ν ι ε : Type*} {G H : GraphModel ν ι ε} {i : ι} {e : ε} {v : ν} {k : ℕ}

namespace GraphModel

instance (G : GraphModel ν ι ε) : HypergraphLike ν ι ε G where
  verts := G.verts
  edges := G.edges
  incs := G.incs
  edgeMap' := G.edgeMap'
  attach' := G.attach'
  IsSource := G.IsSource
  IsTarget := G.IsTarget
  mem_incs_iff := G.mem_incs_iff'

lemma mem_incs_iff (G : GraphModel ν ι ε) ⦃i⦄ : i ∈ I(G) ↔ G.IsSource i ∨ G.IsTarget i :=
  G.mem_incs_iff' (i := i)

lemma ext' {G H : GraphModel ν ι ε}
    (ha : ∀ (i) (hG : i ∈ G.incs) (hH : i ∈ H.incs), (G.attach' ⟨i, hG⟩ : ν) = H.attach' ⟨i, hH⟩)
    (hm : ∀ (i) (hG : i ∈ G.incs) (hH : i ∈ H.incs), (G.edgeMap' ⟨i, hG⟩ : ε) = H.edgeMap' ⟨i, hH⟩)
    (hs : G.IsSource = H.IsSource) (ht : G.IsTarget = H.IsTarget)
    (hi : G.verts = H.verts) (he : G.edges = H.edges) : G = H := by
  have hincs : G.incs = H.incs := by
    ext i
    rw [G.mem_incs_iff', H.mem_incs_iff', hs, ht]
  cases G
  cases H
  cases hi
  cases he
  cases hincs
  simp_all [funext_iff, Subtype.ext_iff]

lemma ext {G H : GraphModel ν ι ε} [Nonempty ν] [Nonempty ε] (ha : attach G = attach H)
    (hm : edgeMap G = edgeMap H) (hs : G.IsSource = H.IsSource) (ht : G.IsTarget = H.IsTarget)
    (hi : G.verts = H.verts) (he : G.edges = H.edges) : G = H := by
  have hattach (i : ι) (hG : i ∈ G.incs) (hH : i ∈ H.incs) :
      (G.attach' ⟨i, hG⟩ : ν) = H.attach' ⟨i, hH⟩ :=
    (val_attach' ⟨i, hG⟩).trans ((congrFun ha i).trans (val_attach' ⟨i, hH⟩).symm)
  have hedge (i : ι) (hG : i ∈ G.incs) (hH : i ∈ H.incs) :
      (G.edgeMap' ⟨i, hG⟩ : ε) = H.edgeMap' ⟨i, hH⟩ :=
    (val_edgeMap' ⟨i, hG⟩).trans ((congrFun hm i).trans (val_edgeMap' ⟨i, hH⟩).symm)
  exact ext' hattach hedge hs ht hi he

lemma ext_of_compatible {G H : GraphModel ν ι ε} (hc : Compatible G H) (hv : G.verts = H.verts)
    (he : G.edges = H.edges) (hi : G.incs = H.incs) : G = H := by
  have hmem (i : ι) : i ∈ I(G) ↔ i ∈ I(H) := Set.ext_iff.mp hi i
  refine ext' (fun _ hiG hiH ↦ hc.attach'_eq hiG hiH)
    (fun _ hiG hiH ↦ hc.edgeMap'_eq hiG hiH) ?_ ?_ hv he <;> ext i
  · change HypergraphLike.IsSource G i ↔ HypergraphLike.IsSource H i
    exact ⟨fun h ↦ (hc.isSource_iff h.mem_incs ((hmem i).mp h.mem_incs)).mp h,
      fun h ↦ (hc.isSource_iff ((hmem i).mpr h.mem_incs) h.mem_incs).mpr h⟩
  change HypergraphLike.IsTarget G i ↔ HypergraphLike.IsTarget H i
  exact ⟨fun h ↦ (hc.isTarget_iff h.mem_incs ((hmem i).mp h.mem_incs)).mp h,
    fun h ↦ (hc.isTarget_iff ((hmem i).mpr h.mem_incs) h.mem_incs).mpr h⟩

instance : PartialOrder (GraphModel ν ι ε) where
  le G H := IsSubgraph G H
  le_refl G := IsSubgraph.refl G
  le_trans G H I hGH hHI := IsSubgraph.trans hGH hHI
  le_antisymm G H hGH hHG := by
    obtain ⟨hv, he, hs, ht⟩ := hGH.antisymm_iff.mp hHG
    exact ext' (fun _ hiG hiH ↦ hGH.attach'_eq hiG hiH) (fun _ hiG hiH ↦ hGH.edgeMap'_eq hiG hiH)
      (funext fun i ↦ propext (hs i)) (funext fun i ↦ propext (ht i)) hv he

def empty (ν ι ε : Type*) : GraphModel ν ι ε where
  verts := ∅
  edges := ∅
  incs := ∅
  edgeMap' i := i.prop.elim
  attach' i := i.prop.elim
  IsSource _ := False
  IsTarget _ := False
  mem_incs_iff' := by simp

@[simp, grind =] lemma empty_verts {ν ι ε : Type*} : V(empty ν ι ε) = ∅ := by rfl
@[simp, grind =] lemma empty_edges {ν ι ε : Type*} : E(empty ν ι ε) = ∅ := by rfl
@[simp, grind =] lemma empty_incs {ν ι ε : Type*} : I(empty ν ι ε) = ∅ := by rfl

instance : OrderBot (GraphModel ν ι ε) where
  bot := empty ν ι ε
  bot_le G := by refine ⟨empty_subset _, empty_subset _, ?_, ?_, ?_, ?_⟩ <;> grind

@[simp, grind =] lemma bot_verts {ν ι ε : Type*} : V((⊥ : GraphModel ν ι ε)) = ∅ := by rfl
@[simp, grind =] lemma bot_edges {ν ι ε : Type*} : E((⊥ : GraphModel ν ι ε)) = ∅ := by rfl
@[simp, grind =] lemma bot_incs {ν ι ε : Type*} : I((⊥ : GraphModel ν ι ε)) = ∅ := by rfl


/-! ### Duality -/

@[expose, simps]
def dual (G : GraphModel ν ι ε) : GraphModel ε ι ν where
  verts := E(G)
  edges := V(G)
  incs := I(G)
  edgeMap' := G.attach'
  attach' := G.edgeMap'
  IsSource := G.IsTarget
  IsTarget := G.IsSource
  mem_incs_iff' := by grind [G.mem_incs_iff]

@[grind =]
lemma verts_dual (G : GraphModel ν ι ε) : V(G.dual) = E(G) := rfl

@[grind =]
lemma incs_dual (G : GraphModel ν ι ε) : I(G.dual) = I(G) := rfl

@[grind =]
lemma edges_dual (G : GraphModel ν ι ε) : E(G.dual) = V(G) := rfl

@[simp]
lemma edgeMap_dual [Nonempty ν] (G : GraphModel ν ι ε) (i : ι) :
    edgeMap G.dual i = attach G i := rfl

@[simp]
lemma attach_dual [Nonempty ε] (G : GraphModel ν ι ε) (i : ι) :
    attach G.dual i = edgeMap G i := rfl

@[simp]
lemma dual_dual (G : GraphModel ν ι ε) : G.dual.dual = G := rfl

@[simp]
lemma mem_incVerts_dual : e ∈ incVerts G.dual v ↔ v ∈ incVerts G e := mem_incEdges (G := G)

lemma dual_bijective : Bijective (dual : GraphModel ν ι ε → _) :=
  ⟨LeftInverse.injective dual_dual, RightInverse.surjective dual_dual⟩

@[simp]
lemma dual_inj : G.dual = H.dual ↔ G = H := dual_bijective.injective.eq_iff

@[simp]
lemma degree_dual (G : GraphModel ν ι ε) (e : ε) : degree G.dual e = order G e := rfl

@[simp]
lemma order_dual (G : GraphModel ν ι ε) (v : ν) : order G.dual v = degree G v := rfl

@[simp]
lemma isUniform_dual : IsUniform G.dual k ↔ IsRegular G k := Iff.rfl

@[simp]
lemma isRegular_dual : IsRegular G.dual k ↔ IsUniform G k := Iff.rfl

variable {W J F V I E : Type*}

def comap (f : J → I) (G : GraphModel V I E) : GraphModel V J E where
  verts := V(G)
  incs := f ⁻¹' I(G)
  edges := E(G)
  edgeMap' j := G.edgeMap' ⟨f j, j.prop⟩
  attach' j := G.attach' ⟨f j, j.prop⟩
  IsSource := G.IsSource ∘ f
  IsTarget := G.IsTarget ∘ f
  mem_incs_iff' := by grind [G.mem_incs_iff]

def vertexMap (f : V → W) (G : GraphModel V I E) : GraphModel W I E where
  verts := f '' V(G)
  incs := I(G)
  edges := E(G)
  edgeMap' := G.edgeMap'
  attach' i := ⟨f (G.attach' i), by use (G.attach' i); simp⟩
  IsSource := G.IsSource
  IsTarget := G.IsTarget
  mem_incs_iff' := by grind [G.mem_incs_iff]

def edgeMap (f : E → F) (G : GraphModel V I E) : GraphModel V I F where
  verts := V(G)
  incs := I(G)
  edges := f '' E(G)
  edgeMap' i := ⟨f (G.edgeMap' i), by use (G.edgeMap' i); simp⟩
  attach' := G.attach'
  IsSource := G.IsSource
  IsTarget := G.IsTarget
  mem_incs_iff' := by grind [G.mem_incs_iff]

lemma attach'_preimage_subset_incs (G : GraphModel V I E) (X : Set V(G)) :
    Subtype.val '' G.attach' ⁻¹' X ⊆ I(G) := by
  rintro i
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
    forall_exists_index]
  exact fun hi _ ↦ hi

def restrictVerts (X : Set V) (G : GraphModel V I E) : GraphModel V I E where
  verts := X
  edges := E(G)
  incs := Subtype.val '' G.attach' ⁻¹' (V(G) ↓∩ X)
  edgeMap' i := G.edgeMap' ⟨i, attach'_preimage_subset_incs _ _ i.prop⟩
  attach' i := by
    refine ⟨G.attach' ⟨i, attach'_preimage_subset_incs _ _ i.prop⟩, ?_⟩
    obtain ⟨j, hj, hji⟩ := i.prop
    obtain rfl : (⟨i.val, attach'_preimage_subset_incs _ _ i.prop⟩ : I(G)) = j :=
      Subtype.ext hji.symm
    exact hj
  IsSource i := i ∈ Subtype.val '' G.attach' ⁻¹' (V(G) ↓∩ X) ∧ G.IsSource i
  IsTarget i := i ∈ Subtype.val '' G.attach' ⁻¹' (V(G) ↓∩ X) ∧ G.IsTarget i
  mem_incs_iff' i := by
    rw [← and_or_left, ← G.mem_incs_iff]
    exact ⟨fun hi ↦ ⟨hi, attach'_preimage_subset_incs _ _ hi⟩, And.left⟩

def restrictEdges (F : Set E) (G : GraphModel V I E) : GraphModel V I E :=
  (G.dual.restrictVerts F).dual

def removeIsolatedVerts (G : GraphModel V I E) : GraphModel V I E where
  verts := Subtype.val '' range G.attach'
  edges := Subtype.val '' range G.edgeMap'
  incs := I(G)
  edgeMap' i := ⟨G.edgeMap' i, by
    simp only [mem_image, mem_range, Subtype.exists, exists_and_right, exists_eq_right,
      Subtype.coe_eta, Subtype.coe_prop, exists_const]
    exact ⟨i, i.prop, rfl⟩⟩
  attach' i := ⟨G.attach' i, by
    simp only [mem_image, mem_range, Subtype.exists, exists_and_right, exists_eq_right,
      Subtype.coe_eta, Subtype.coe_prop, exists_const]
    exact ⟨i, i.prop, rfl⟩⟩
  IsSource i := G.IsSource i
  IsTarget i := G.IsTarget i
  mem_incs_iff' := G.mem_incs_iff'

noncomputable def incidenceMap (φ : I → J) (G : GraphModel V I E) : GraphModel V J E where
  verts := V(G)
  edges := E(G)
  incs := {j | ∃ i : I(G), φ i = j ∧
    ∀ i' : I(G), φ i' = j → G.attach' i = G.attach' i' ∧ G.edgeMap' i = G.edgeMap' i'}
  edgeMap' j := G.edgeMap' j.prop.choose
  attach' j := G.attach' j.prop.choose
  IsSource j := j ∈ {j | ∃ i : I(G), φ i = j ∧ ∀ i' : I(G), φ i' = j → G.attach' i = G.attach' i' ∧
    G.edgeMap' i = G.edgeMap' i'} ∧ ∃ i : I(G), φ i = j ∧ G.IsSource i
  IsTarget j := j ∈ {j | ∃ i : I(G), φ i = j ∧ ∀ i' : I(G), φ i' = j → G.attach' i = G.attach' i' ∧
    G.edgeMap' i = G.edgeMap' i'} ∧ ∃ i : I(G), φ i = j ∧ G.IsTarget i
  mem_incs_iff' j := by
    rw [← and_or_left]
    refine ⟨fun hj ↦ ⟨hj, ?_⟩, And.left⟩
    obtain ⟨i, hi, -⟩ := hj
    exact (G.mem_incs_iff.mp i.property).elim
      (fun hs ↦ Or.inl ⟨i, hi, hs⟩) (fun ht ↦ Or.inr ⟨i, hi, ht⟩)

end GraphModel

def HypergraphLike.toModel {Gr : Type*} (G : Gr) [HypergraphLike ν ι ε G] : GraphModel ν ι ε where
  verts := V(G)
  edges := E(G)
  incs := I(G)
  edgeMap' := edgeMap'
  attach' := attach'
  IsSource := IsSource (G := G)
  IsTarget := IsTarget (G := G)
  mem_incs_iff' := mem_incs_iff

def HypergraphLike.toModelIso {Gr : Type*} (G : Gr) [HypergraphLike ν ι ε G] :
    Iso (HypergraphLike.toModel G) G :=
  Iso.ofEquivs (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
