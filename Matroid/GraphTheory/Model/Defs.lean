module

public import Matroid.GraphTheory.HypergraphLike.Hom
public import Matroid.GraphTheory.HypergraphLike.Subgraph
public import Matroid.GraphTheory.HypergraphLike.Compatibility

open Set Function HypergraphLike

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
  mem_incs_iff ⦃i⦄ : i ∈ incs ↔ IsSource i ∨ IsTarget i

variable {ν ι ε : Type*}

namespace GraphModel

instance (G : GraphModel ν ι ε) : HypergraphLike ν ι ε G where
  verts := G.verts
  edges := G.edges
  incs := G.incs
  edgeMap' := G.edgeMap'
  attach' := G.attach'
  IsSource := G.IsSource
  IsTarget := G.IsTarget
  mem_incs_iff := G.mem_incs_iff

lemma ext' {G H : GraphModel ν ι ε}
    (ha : ∀ (i) (hG : i ∈ G.incs) (hH : i ∈ H.incs), (G.attach' ⟨i, hG⟩ : ν) = H.attach' ⟨i, hH⟩)
    (hm : ∀ (i) (hG : i ∈ G.incs) (hH : i ∈ H.incs), (G.edgeMap' ⟨i, hG⟩ : ε) = H.edgeMap' ⟨i, hH⟩)
    (hs : G.IsSource = H.IsSource) (ht : G.IsTarget = H.IsTarget)
    (hi : G.verts = H.verts) (he : G.edges = H.edges) : G = H := by
  have hincs : G.incs = H.incs := by
    ext i
    rw [G.mem_incs_iff, H.mem_incs_iff, hs, ht]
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
  mem_incs_iff := by simp

@[simp, grind =] lemma empty_verts {ν ι ε : Type*} : V(empty ν ι ε) = ∅ := by rfl
@[simp, grind =] lemma empty_edges {ν ι ε : Type*} : E(empty ν ι ε) = ∅ := by rfl
@[simp, grind =] lemma empty_incs {ν ι ε : Type*} : I(empty ν ι ε) = ∅ := by rfl

instance : OrderBot (GraphModel ν ι ε) where
  bot := empty ν ι ε
  bot_le G := by refine ⟨empty_subset _, empty_subset _, ?_, ?_, ?_, ?_⟩ <;> grind

@[simp, grind =] lemma bot_verts {ν ι ε : Type*} : V((⊥ : GraphModel ν ι ε)) = ∅ := by rfl
@[simp, grind =] lemma bot_edges {ν ι ε : Type*} : E((⊥ : GraphModel ν ι ε)) = ∅ := by rfl
@[simp, grind =] lemma bot_incs {ν ι ε : Type*} : I((⊥ : GraphModel ν ι ε)) = ∅ := by rfl

end GraphModel

def HypergraphLike.toModel {Gr : Type*} (G : Gr) [HypergraphLike ν ι ε G] : GraphModel ν ι ε where
  verts := V(G)
  edges := E(G)
  incs := I(G)
  edgeMap' := edgeMap'
  attach' := attach'
  IsSource := IsSource (G := G)
  IsTarget := IsTarget (G := G)
  mem_incs_iff := mem_incs_iff

def HypergraphLike.toModelIso {Gr : Type*} (G : Gr) [HypergraphLike ν ι ε G] :
    Iso (HypergraphLike.toModel G) G :=
  Iso.ofEquivs (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
