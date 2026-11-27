/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon
-/
module

public import Matroid.GraphTheory.Graph.Finite
public import Matroid.GraphTheory.Pseudograph.Basic
public import Matroid.GraphTheory.HypergraphLike.Orientation
public import Matroid.GraphTheory.Graph.Hom.Basic
public import Matroid.GraphTheory.HypergraphLike.Graph.Hom
public import Matroid.GraphTheory.HypergraphLike.Hom

/-!
# Pseudographs and their coarse graphs

This file develops the coarse graph of a pseudograph, its incidence and morphism API,
the quotient by incidence relabelling, and chosen pseudograph presentations of graphs.
-/

@[expose] public section

open Set HypergraphLike

namespace Pseudograph

open Function

/-! ## Forgetting incidence labels -/

section

variable {V I J E : Type*} {G : Pseudograph V I E}

/-- Forget the names of incidences and retain only the ordinary undirected graph. -/
@[simps]
def toGraph (G : Pseudograph V I E) : Graph V E where
  vertexSet := V(G)
  IsLink := IsLink G
  edgeSet := E(G)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h h' ↦ h.left_eq_or_eq h'
  edge_mem_iff_exists_isLink _ := mem_edges_iff_exists_isLink
  left_mem_of_isLink _ _ _ hxy := IsLink.left_mem_vertexSet hxy

/-- Forgetting incidence labels preserves finiteness. -/
instance [HypergraphLike.Finite G] : G.toGraph.Finite where
  vertexSet_finite := HypergraphLike.Finite.vertexSet_finite
  edgeSet_finite := HypergraphLike.Finite.edgeSet_finite

end

/-! ## Incidences and orientation endpoints -/

section

variable {V I E : Type*} {P : Pseudograph V I E} {i j : I(P)}

lemma mem_edgeSet_iff {e : E} : e ∈ E(P) ↔ ∃ i : I(P), P.edgeMap' i = e := by
  change e ∈ P.edgeSet ↔ _
  rw [← P.edgeMap_range]
  rfl

lemma toGraph_isLink_iff {e : E} {x y : V} :
    P.toGraph.IsLink e x y ↔
      ∃ i : I(P), P.edgeMap' i = e ∧ P.attach' i = x ∧ P.attach' (P.other' i) = y := by
  constructor
  · rintro ⟨l⟩
    let i : I(P) := ⟨l.source, l.isSource_source⟩
    let j : I(P) := ⟨l.target, l.isTarget_target⟩
    have hj : j = P.other' i :=
      (P.edgeMap'_eq i j (l.edgeMap'_source.trans l.edgeMap'_target.symm)).resolve_left
        (fun h ↦ l.source_ne_target (congrArg Subtype.val h).symm)
    exact ⟨i, l.edgeMap'_source, l.attach'_source, hj ▸ l.attach'_target⟩
  · rintro ⟨i, he, hx, hy⟩
    exact ⟨⟨i.val, (P.other' i).val, (Subtype.coe_ne_coe.mpr (P.other'_ne i)).symm,
      i.property, (P.other' i).property, he, (P.edgeMap'_other' i).trans he, hx, hy⟩⟩

lemma isLink_edgeMap_attach (P : Pseudograph V I E) (i : I(P)) :
    P.toGraph.IsLink (P.edgeMap' i) (P.attach' i) (P.attach' (P.other' i)) :=
  toGraph_isLink_iff.mpr ⟨i, rfl, rfl, rfl⟩

end

section

variable {V I E : Type*} {P : Pseudograph V I E} {e : E}

lemma _root_.HypergraphLike.IncidenceAt.isLink_source_target (i : IncidenceAt P e) :
    P.toGraph.IsLink e i.source i.target :=
  Pseudograph.toGraph_isLink_iff.mpr ⟨i.1, i.2, rfl, rfl⟩

lemma _root_.HypergraphLike.Orientation.isLink_source_target (O : Orientation P) (e : E(P)) :
    P.toGraph.IsLink e (O.source e) (O.target e) :=
  (O e).isLink_source_target

-- namespace Equiv

-- /-- Incidence relabelling restricts to an equivalence of the fibres over every ambient edge. -/
-- def incidenceAtEquiv (F : P.Equiv Q) (e : E) : (IncidenceAt P) e ≃ (IncidenceAt Q) e where
--   toFun i := ⟨F.incEquiv i.1, by
--     calc
--       Q.edgeMap' (F.incEquiv i.1) = P.edgeMap' i.1 := F.edge_eq i.1
--       _ = e := i.2⟩
--   invFun j := ⟨F.incEquiv.symm j.1, by
--     have h := F.edge_eq (F.incEquiv.symm j.1)
--     calc
--       P.edgeMap' (F.incEquiv.symm j.1) = Q.edgeMap' j.1 := by simpa using h.symm
--       _ = e := j.2⟩
--   left_inv i := by
--     apply Subtype.ext
--     simp
--   right_inv j := by
--     apply Subtype.ext
--     simp

-- @[simp]
-- lemma incidenceAtEquiv_other (F : P.Equiv Q) (e : E) (i : (IncidenceAt P) e) :
--     F.incidenceAtEquiv e i.other = (F.incidenceAtEquiv e i).other := by
--   apply Subtype.ext
--   exact F.map_other i.1

-- /-- Transport a global orientation through an incidence relabelling. -/
-- def mapOrientation (F : P.Equiv Q) (O : (Orientation P)) : (Orientation Q) :=
--   fun e ↦ F.incidenceAtEquiv e.1 (O (F.edgeEquiv.symm e))

-- @[simp]
-- lemma mapOrientation_apply_val (F : P.Equiv Q) (O : (Orientation P)) (e : E(Q)) :
--     (F.mapOrientation O e).1 = F.incEquiv (O (F.edgeEquiv.symm e)).1 :=
--   rfl

-- @[simp]
-- lemma mapOrientation_reverse (F : P.Equiv Q) (O : (Orientation P)) :
--     F.mapOrientation O.reverse = (F.mapOrientation O).reverse := by
--   funext e
--   apply Subtype.ext
--   exact F.map_other _

-- end Equiv


end

/-! ## Homomorphisms and embeddings -/

section

variable {V I E W J F U K L : Type*} {P : Pseudograph V I E} {Q : Pseudograph W J F}
  {R : Pseudograph U K L}

/-- Forget incidence labels in a shared graph homomorphism. -/
def _root_.HypergraphLike.Hom.toGraphHom (f : Hom P Q) : P.toGraph.Hom Q.toGraph where
  vertMap := f.vertMap'
  edgeMap := f.edgeMap'
  map_isLink := by
    intro e x y h
    obtain ⟨i, he, hx, hy⟩ := toGraph_isLink_iff.mp h
    apply toGraph_isLink_iff.mpr
    refine ⟨f.incMap' i, ?_, ?_, ?_⟩
    · exact (congrArg Subtype.val (f.map_edgeMap' i)).trans
        (congrArg (fun e ↦ (f.edgeMap' e).val) (Subtype.ext he))
    · exact (congrArg Subtype.val (f.map_attach' i)).trans
        (congrArg (fun v ↦ (f.vertMap' v).val) (Subtype.ext hx))
    · have ho : f.incMap' (P.other' i) = Q.other' (f.incMap' i) := f.map_other' i
      rw [← ho]
      exact (congrArg Subtype.val (f.map_attach' (P.other' i))).trans
        (congrArg (fun v ↦ (f.vertMap' v).val) (Subtype.ext hy))

/-- Forget incidence labels in a heterogeneous embedding. -/
def _root_.HypergraphLike.Emb.toGraphEmb (f : Emb P Q) : P.toGraph.Emb Q.toGraph where
  toHom := f.toHom.toGraphHom
  vertMap_injective := f.vertMap'_injective
  edgeMap_injective := f.edgeMap'_injective

section

variable {Q : Pseudograph V J E} {R : Pseudograph V K E}

/-- An embedding fixing vertex and edge labels, while allowing incidence relabelling. -/
structure Embedding (P : Pseudograph V I E) (Q : Pseudograph V J E) where
  vertexSet_mono : P.vertexSet ⊆ Q.vertexSet
  incidenceEmbedding : I(P) ↪ I(Q)
  map_attach : ∀ i, Q.attach' (incidenceEmbedding i) = P.attach' i
  map_edge : ∀ i, Q.edgeMap' (incidenceEmbedding i) = P.edgeMap' i

attribute [simp] Embedding.map_attach Embedding.map_edge

namespace Embedding

/-- An embedding fixing vertex and edge labels is determined by its incidence map. -/
@[ext]
lemma ext {f g : Embedding P Q} (h : f.incidenceEmbedding = g.incidenceEmbedding) : f = g := by
  cases f
  cases g
  cases h
  rfl

protected def refl (P : Pseudograph V I E) : Embedding P P where
  vertexSet_mono := .rfl
  incidenceEmbedding := .refl _
  map_attach _ := rfl
  map_edge _ := rfl

protected def trans (f : Embedding P Q) (g : Embedding Q R) : Embedding P R where
  vertexSet_mono := f.vertexSet_mono.trans g.vertexSet_mono
  incidenceEmbedding := f.incidenceEmbedding.trans g.incidenceEmbedding
  map_attach i := (g.map_attach _).trans (f.map_attach i)
  map_edge i := (g.map_edge _).trans (f.map_edge i)

def vertexEmbedding (f : Embedding P Q) : V(P) ↪ V(Q) :=
  ⟨fun v ↦ ⟨v.val, f.vertexSet_mono v.property⟩, by
    intro x y h
    exact Subtype.ext (congrArg (fun z : V(Q) ↦ z.val) h)⟩

lemma edgeSet_mono (f : Embedding P Q) : E(P) ⊆ E(Q) := by
  rintro e he
  obtain ⟨i, rfl⟩ := mem_edgeSet_iff.mp he
  rw [← f.map_edge i]
  exact Q.edgeMap'_mem _

def edgeEmbedding (f : Embedding P Q) : E(P) ↪ E(Q) :=
  ⟨fun e ↦ ⟨e.val, f.edgeSet_mono e.property⟩, by
    intro x y h
    exact Subtype.ext (congrArg (fun z : E(Q) ↦ z.val) h)⟩

/-- The shared heterogeneous embedding underlying a label-preserving embedding. -/
def toIsoEmbedding (f : Embedding P Q) : Emb P Q := by
  let g : HypergraphLike.IncEmb P Q := HypergraphLike.IncEmb.ofEmbeddings
    f.vertexEmbedding f.incidenceEmbedding f.edgeEmbedding
    (fun i ↦ Subtype.ext (f.map_attach i)) (fun i ↦ Subtype.ext (f.map_edge i))
    (fun i _ ↦ (f.incidenceEmbedding i).property)
    (fun i _ ↦ (f.incidenceEmbedding i).property)
  exact HypergraphLike.Emb.ofIncEmb g g.isLocallySurjective

def toHom (f : Embedding P Q) : Hom P Q := f.toIsoEmbedding.toHom

@[simp]
lemma map_other (f : Embedding P Q) (i : I(P)) :
    f.incidenceEmbedding (P.other' i) = Q.other' (f.incidenceEmbedding i) :=
  f.toIsoEmbedding.toIncEmb.map_other' i

theorem toGraph_le (f : Embedding P Q) : P.toGraph ≤ Q.toGraph where
  vertexSet_mono := f.vertexSet_mono
  isLink_mono := by
    intro e x y h
    obtain ⟨i, he, hx, hy⟩ := toGraph_isLink_iff.mp h
    apply toGraph_isLink_iff.mpr
    exact ⟨f.incidenceEmbedding i, (f.map_edge i).trans he,
      (f.map_attach i).trans hx, by rw [← f.map_other, f.map_attach, hy]⟩

def toGraphEmb (f : Embedding P Q) : P.toGraph.Emb Q.toGraph :=
  f.toIsoEmbedding.toGraphEmb

end Embedding

end

variable {Q : Pseudograph V J E}

def _root_.HypergraphLike.Emb.toEmbedding (f : Emb P Q)
    (hV : ∀ v : V(P), (f.vertMap' v).val = v.val)
    (hE : ∀ e : E(P), (f.edgeMap' e).val = e.val) : Pseudograph.Embedding P Q where
  vertexSet_mono v hv := by
    have h := (f.vertMap' ⟨v, hv⟩).property
    change (f.vertMap' ⟨v, hv⟩).val ∈ Q.vertexSet at h
    rwa [hV] at h
  incidenceEmbedding := f.incEmbedding
  map_attach i := (congrArg Subtype.val (f.map_attach' i)).trans (hV _)
  map_edge i := (congrArg Subtype.val (f.map_edgeMap' i)).trans (hE _)

end

/-! ## Incidence relabelling and the coarse quotient -/

section

open Classical Graph

universe uV uI uJ uK uE

variable {V : Type uV} {E : Type uE} {I : Type uI} {J : Type uJ} {K : Type uK}
  {P : Pseudograph V I E} {Q : Pseudograph V J E} {R : Pseudograph V K E}

/-- An incidence relabelling between pseudographs on the same ambient vertex and edge types.

The vertex and edge labels are fixed; only incidence labels are allowed to move. -/
protected structure Equiv (P : Pseudograph V I E) (Q : Pseudograph V J E) where
  vertexSet_eq : V(P) = V(Q)
  incEquiv : I(P) ≃ I(Q)
  edge_eq : ∀ i, Q.edgeMap' (incEquiv i) = P.edgeMap' i
  vertex_eq : ∀ i, Q.attach' (incEquiv i) = P.attach' i

attribute [simp, grind =] Equiv.edge_eq Equiv.vertex_eq

namespace Equiv

@[simp, grind =]
lemma map_other (F : P.Equiv Q) (i : I(P)) : F.incEquiv (P.other' i) = Q.other' (F.incEquiv i) := by
  have he : Q.edgeMap' (F.incEquiv i) = Q.edgeMap' (F.incEquiv (P.other' i)) := by
    rw [F.edge_eq, F.edge_eq, P.edgeMap'_other']
  obtain hEq | hOther :=
    (GraphLike.edgeMap'_val_eq_iff (F.incEquiv i) (F.incEquiv (P.other' i))).1 he
  · exact (P.other'_ne i (F.incEquiv.injective hEq)).elim
  exact hOther

protected def refl (P : Pseudograph V I E) : P.Equiv P where
  vertexSet_eq := rfl
  incEquiv := _root_.Equiv.refl _
  edge_eq := fun _ ↦ rfl
  vertex_eq := fun _ ↦ rfl

protected def symm (F : P.Equiv Q) : Q.Equiv P where
  vertexSet_eq := F.vertexSet_eq.symm
  incEquiv := F.incEquiv.symm
  edge_eq := by
    intro j
    simpa using (F.edge_eq (F.incEquiv.symm j)).symm
  vertex_eq := by
    intro j
    simpa using (F.vertex_eq (F.incEquiv.symm j)).symm

protected def trans (F : P.Equiv Q) (F' : Q.Equiv R) : P.Equiv R where
  vertexSet_eq := F.vertexSet_eq.trans F'.vertexSet_eq
  incEquiv := F.incEquiv.trans F'.incEquiv
  edge_eq i := by
    simp only [Equiv.trans_apply]
    rw [F'.edge_eq, F.edge_eq]
  vertex_eq i := by
    simp only [Equiv.trans_apply]
    rw [F'.vertex_eq, F.vertex_eq]

lemma edgeSet_eq (F : P.Equiv Q) : E(P) = E(Q) := by
  ext e
  simp only [mem_edgeSet_iff]
  constructor <;> rintro ⟨i, rfl⟩
  · exact ⟨F.incEquiv i, F.edge_eq i⟩
  refine ⟨F.incEquiv.symm i, ?_⟩
  simpa using (F.edge_eq (F.incEquiv.symm i)).symm

/-- Identity-on-labels equivalence of the vertex subtypes. -/
@[simps (attr := grind =)]
def vertexEquiv (F : P.Equiv Q) : V(P) ≃ V(Q) where
  toFun v := ⟨v.1, F.vertexSet_eq ▸ v.2⟩
  invFun v := ⟨v.1, F.vertexSet_eq.symm ▸ v.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Identity-on-labels equivalence of the edge subtypes. -/
@[simps (attr := grind =)]
def edgeEquiv (F : P.Equiv Q) : E(P) ≃ E(Q) where
  toFun e := ⟨e.1, F.edgeSet_eq ▸ e.2⟩
  invFun e := ⟨e.1, F.edgeSet_eq.symm ▸ e.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Regard incidence relabelling as a shared isomorphism fixing vertex and edge labels. -/
def toIso (F : P.Equiv Q) : HypergraphLike.Iso P Q :=
  HypergraphLike.Iso.ofEquivs F.vertexEquiv F.incEquiv F.edgeEquiv
    (fun i ↦ Subtype.ext (F.vertex_eq i)) (fun i ↦ Subtype.ext (F.edge_eq i))
    (fun i ↦ iff_of_true (F.incEquiv i).property i.property)
    (fun i ↦ iff_of_true (F.incEquiv i).property i.property)

-- Propositional rewrites let congruence rules update dependent path endpoints as well.
@[simp]
lemma toIso_vertMap' (F : P.Equiv Q) : F.toIso.vertMap' = F.vertexEquiv := funext fun _ ↦ rfl

@[simp]
lemma toIso_incMap' (F : P.Equiv Q) : F.toIso.incMap' = F.incEquiv := funext fun _ ↦ rfl

@[simp]
lemma toIso_edgeMap' (F : P.Equiv Q) : F.toIso.edgeMap' = F.edgeEquiv := funext fun _ ↦ rfl

@[simp]
lemma toIso_symm_vertMap' (F : P.Equiv Q) :
    F.toIso.symm.vertMap' = F.vertexEquiv.symm := funext fun _ ↦ rfl

@[simp]
lemma toIso_symm_incMap' (F : P.Equiv Q) :
    F.toIso.symm.incMap' = F.incEquiv.symm := funext fun _ ↦ rfl

@[simp]
lemma toIso_symm_edgeMap' (F : P.Equiv Q) :
    F.toIso.symm.edgeMap' = F.edgeEquiv.symm := funext fun _ ↦ rfl

@[simp]
lemma toIso_refl (P : Pseudograph V I E) : (Equiv.refl P).toIso = HypergraphLike.Iso.id P := rfl

@[simp]
lemma toIso_symm (F : P.Equiv Q) : F.symm.toIso = F.toIso.symm := rfl

lemma toIso_trans (F : P.Equiv Q) (F' : Q.Equiv R) :
    (F.trans F').toIso = F.toIso.comp F'.toIso := rfl

/-- Incidence equivalence preserves the coarse graph exactly. -/
theorem toGraph_eq (F : P.Equiv Q) : P.toGraph = Q.toGraph := by
  apply Graph.ext F.vertexSet_eq
  intro e x y
  simp only [toGraph_isLink_iff]
  refine ⟨fun ⟨i, hiE, hiV, hiO⟩ ↦ ⟨F.incEquiv i, ?_, ?_, ?_⟩,
    fun ⟨i, hiE, hiV, hiO⟩ ↦ ⟨F.symm.incEquiv i, ?_, ?_, ?_⟩⟩
  on_goal 3 => rw [← F.map_other, F.vertex_eq, hiO]
  on_goal 5 => rw [← F.symm.map_other, F.symm.vertex_eq, hiO]
  all_goals grind

end Equiv

open Classical in
/-! ## Loop reflections

The fibres of `toGraph` carry a nontrivial automorphism group as soon as the graph has a loop,
which is why no construction can single out a pseudograph of a coarse graph, and why an
identification of two pseudographs must be carried as an `Equiv` rather than recovered from an
equality of their coarse graphs. -/

/-- Exchanging the two incidences of a loop is an automorphism of the pseudograph.

The hypothesis is exactly that `i` is an incidence of a loop; no assumption is made about the
other edges, and they are all left fixed. -/
noncomputable def loopSwap (P : Pseudograph V I E) (i : I(P))
    (h : P.attach' (P.other' i) = P.attach' i) : P.Equiv P where
  vertexSet_eq := rfl
  incEquiv := Equiv.swap i (P.other' i)
  edge_eq j := by
    obtain rfl | hji := eq_or_ne j i
    · rw [Equiv.swap_apply_left, P.edgeMap'_other']
    obtain rfl | hjo := eq_or_ne j (P.other' i)
    · rw [Equiv.swap_apply_right]
      exact (P.edgeMap'_other' i).symm
    rw [Equiv.swap_apply_of_ne_of_ne hji hjo]
  vertex_eq j := by
    obtain rfl | hji := eq_or_ne j i
    · rwa [Equiv.swap_apply_left]
    obtain rfl | hjo := eq_or_ne j (P.other' i)
    · rw [Equiv.swap_apply_right]
      exact h.symm
    rw [Equiv.swap_apply_of_ne_of_ne hji hjo]

/-- Note both this and `loopSwap_incEquiv_other` are `rw`-only where it matters: the index of a
half-edge occurs in the *type* of `Realization.halfPath P i`, so `simp` will not rewrite it there,
while `rw` abstracts the occurrences in the type along with the rest. -/
@[simp]
lemma loopSwap_incEquiv_self (P : Pseudograph V I E) (i : I(P))
    (h : P.attach' (P.other' i) = P.attach' i) : (P.loopSwap i h).incEquiv i = P.other' i :=
  Equiv.swap_apply_left i (P.other' i)

@[simp]
lemma loopSwap_incEquiv_other (P : Pseudograph V I E) (i : I(P))
    (h : P.attach' (P.other' i) = P.attach' i) : (P.loopSwap i h).incEquiv (P.other' i) = i :=
  Equiv.swap_apply_right i (P.other' i)

/-- Incidence relabelling, regarded merely as a relation on pseudographs. -/
def IncidenceRel (P : Pseudograph V I E) (Q : Pseudograph V J E) : Prop := Nonempty (P.Equiv Q)

instance incidenceSetoid : Setoid (Σ I : Type (max uV uE), Pseudograph V I E) where
  r P Q := IncidenceRel P.2 Q.2
  iseqv := {
    refl := fun P ↦ ⟨Equiv.refl P.2⟩
    symm := fun ⟨F⟩ ↦ ⟨F.symm⟩
    trans := fun ⟨F⟩ ⟨F'⟩ ↦ ⟨F.trans F'⟩ }

/-- The literal quotient of pseudographs by incidence relabelling.

This type is primarily useful as a classification/specification object.  The existing `Graph V E`
is the preferred concrete implementation of the quotient. -/
abbrev QuotientGraph (V E : Type*) :=
  Quotient (incidenceSetoid (V := V) (E := E))

/-- Forget incidences on the quotient. -/
def quotientToGraph : QuotientGraph V E → Graph V E :=
  Quotient.lift (fun P ↦ P.2.toGraph) (fun _ _ ⟨F⟩ ↦ F.toGraph_eq)

/-! ## Every coarse graph has a pseudograph -/

/-- A noncomputably chosen ordered representative of the unordered ends of an edge. -/
noncomputable def chosenLink (G : Graph V E) (e : {e : E // e ∈ G.edgeSet}) :
    {p : ({v : V // v ∈ G.vertexSet} × {v : V // v ∈ G.vertexSet}) //
      G.IsLink e.1 p.1.1 p.2.1} :=
  have hex := G.exists_isLink_of_mem_edgeSet e.2
  have hxy := hex.choose_spec.choose_spec
  ⟨(⟨hex.choose, hxy.left_mem⟩, ⟨hex.choose_spec.choose, hxy.right_mem⟩), hxy⟩

/-- A chosen pseudograph of a coarse graph.

The `Bool` coordinate is only pseudograph data.  Reversing it independently on any edge gives an
incidence-equivalent pseudograph, and the quotient theorem below proves that no such choice is
visible in `Graph`. -/
noncomputable def ofGraph (G : Graph V E) :
    Pseudograph V (ULift.{uV} (E(G) × Bool)) E where
  vertexSet := G.vertexSet
  incidenceSet := univ
  edgeSet := G.edgeSet
  attach' i := if i.val.down.2 then (chosenLink G i.val.down.1).1.2.1
    else (chosenLink G i.val.down.1).1.1.1
  edgeMap' i := i.val.down.1.val
  edgeMap'_mem i := i.val.down.1.property
  attach'_mem i := by
    split_ifs
    · exact (chosenLink G i.val.down.1).1.2.2
    exact (chosenLink G i.val.down.1).1.1.2
  edgeMap_range := by
    ext e
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.val.down.1.property,
      fun he ↦ ⟨⟨ULift.up (⟨e, he⟩, false), mem_univ _⟩, rfl⟩⟩
  other' i := ⟨ULift.up (i.val.down.1, !i.val.down.2), mem_univ _⟩
  other'_ne i h := by
    have hb := congrArg (fun t : _ => t.val.down.2) h
    simp at hb
  edgeMap'_other' _ := rfl
  edgeMap'_eq i j h := by
    have he : i.val.down.1 = j.val.down.1 := Subtype.ext h
    rcases eq_or_ne j.val.down.2 i.val.down.2 with hb | hb
    · exact Or.inl (Subtype.ext (ULift.ext (Prod.ext he.symm hb)))
    · exact Or.inr (Subtype.ext (ULift.ext (Prod.ext he.symm (Bool.eq_not_iff.mpr hb))))

private def ofGraphInc (G : Graph V E) (e : {e : E // e ∈ G.edgeSet}) (b : Bool) :
    I(ofGraph G) := ⟨ULift.up (e, b), mem_univ _⟩

private lemma ofGraphInc_self (G : Graph V E) (i : I(ofGraph G)) :
    ofGraphInc G i.val.down.1 i.val.down.2 = i := Subtype.ext (ULift.up_down i.val)

private lemma ofGraphInc_other (G : Graph V E) (e : {e : E // e ∈ G.edgeSet}) (b : Bool) :
    (ofGraph G).other' (ofGraphInc G e b) = ofGraphInc G e (!b) := rfl

private lemma ofGraphInc_vertex (G : Graph V E) (e : {e : E // e ∈ G.edgeSet}) (b : Bool) :
    (ofGraph G).attach' (ofGraphInc G e b) =
    if b then (chosenLink G e).1.2.1 else (chosenLink G e).1.1.1 := rfl

private lemma ofGraphInc_edge (G : Graph V E) (e : {e : E // e ∈ G.edgeSet}) (b : Bool) :
    (ofGraph G).edgeMap' (ofGraphInc G e b) = e.1 := rfl

/-- Each incidence of the chosen pseudograph of `G` is a link of `G`. -/
lemma ofGraph_isLink (G : Graph V E) (i : I(ofGraph G)) :
    G.IsLink ((ofGraph G).edgeMap' i) ((ofGraph G).attach' i)
      ((ofGraph G).attach' ((ofGraph G).other' i)) := by
  cases h : i.val.down.2
  · rw [← ofGraphInc_self G i, ofGraphInc_edge, ofGraphInc_vertex, ofGraphInc_other,
      ofGraphInc_vertex]
    simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact (chosenLink G i.val.down.1).2
  rw [← ofGraphInc_self G i, ofGraphInc_edge, ofGraphInc_vertex, ofGraphInc_other,
    ofGraphInc_vertex]
  simp only [h, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  exact (chosenLink G i.val.down.1).2.symm

@[simp]
theorem toGraph_ofGraph (G : Graph V E) : (ofGraph G).toGraph = G := by
  refine Graph.ext (by rfl) fun e x y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, rfl, rfl, rfl⟩ := toGraph_isLink_iff.mp h
    exact ofGraph_isLink G i
  apply toGraph_isLink_iff.mpr
  let e' : {e : E // e ∈ G.edgeSet} := ⟨e, h.edge_mem⟩
  have hc := (chosenLink G e').2
  obtain hsame | hswap := hc.eq_and_eq_or_eq_and_eq h
  · refine ⟨ofGraphInc G e' false, rfl, ?_, ?_⟩
    · simpa [ofGraphInc_vertex] using hsame.1
    · rw [ofGraphInc_other, ofGraphInc_vertex]
      simpa using hsame.2
  refine ⟨ofGraphInc G e' true, rfl, ?_, ?_⟩
  · simpa [ofGraphInc_vertex] using hswap.2
  rw [ofGraphInc_other, ofGraphInc_vertex]
  simpa using hswap.1

@[simp]
lemma ofGraph_vertexSet (G : Graph V E) : V(ofGraph G) = V(G) :=
  rfl

@[simp]
lemma ofGraph_edgeSet (G : Graph V E) : E(ofGraph G) = E(G) := by
  rfl

/-- The chosen incidence presentation of a finite graph is finite in the shared interface. -/
instance ofGraph_finite (G : Graph V E) [G.Finite] : HypergraphLike.Finite (ofGraph G) :=
  GraphLike.finite_of_finite_verts_edges
    (by simpa only [ofGraph_vertexSet] using G.vertexSet_finite)
    (by simpa only [ofGraph_edgeSet] using G.edgeSet_finite)

/-! ## Classification of the fibres of `toGraph` -/

lemma vertexSet_eq_of_toGraph_eq (h : P.toGraph = Q.toGraph) : P.vertexSet = Q.vertexSet := by
  exact congrArg Graph.vertexSet h

lemma edgeSet_eq_of_toGraph_eq (h : P.toGraph = Q.toGraph) : P.edgeSet = Q.edgeSet := by
  exact congrArg Graph.edgeSet h

noncomputable def chosenInc (P : Pseudograph V I E) {e : E} (he : e ∈ P.edgeSet) : I(P) :=
  (mem_edgeSet_iff.mp he).choose

lemma chosenInc_edge (P : Pseudograph V I E) {e : E} (he : e ∈ P.edgeSet) :
    P.edgeMap' (chosenInc P he) = e :=
  (mem_edgeSet_iff.mp he).choose_spec

lemma chosenInc_congr (P : Pseudograph V I E) {e e' : E} (he : e ∈ P.edgeSet)
    (he' : e' ∈ P.edgeSet) (h : e = e') : chosenInc P he = chosenInc P he' := by
  subst h
  exact congrArg (chosenInc P (e := e)) (Subsingleton.elim _ _)

lemma chosenInc_repr (P : Pseudograph V I E) {e : E} (he : e ∈ P.edgeSet) :
    chosenInc P (P.edgeMap'_mem (chosenInc P he)) = chosenInc P he :=
  chosenInc_congr P _ _ (chosenInc_edge P he)

lemma chosenInc_repr_other (P : Pseudograph V I E) {e : E} (he : e ∈ P.edgeSet) :
    chosenInc P (P.edgeMap'_mem (P.other' (chosenInc P he))) = chosenInc P he :=
  chosenInc_congr P _ _ (by rw [P.edgeMap'_other', chosenInc_edge])

lemma eq_chosenInc_or_other (P : Pseudograph V I E) (i : I(P)) :
    i = chosenInc P (P.edgeMap'_mem i) ∨
      i = P.other' (chosenInc P (P.edgeMap'_mem i)) := by
  apply (GraphLike.edgeMap'_val_eq_iff (chosenInc P (P.edgeMap'_mem i)) i).1
  exact (chosenInc_edge P (P.edgeMap'_mem i)).trans rfl

lemma isLink_transfer (h : P.toGraph = Q.toGraph) (i : I(P)) :
    ∃ j : I(Q), Q.edgeMap' j = P.edgeMap' i ∧ Q.attach' j = P.attach' i ∧
      Q.attach' (Q.other' j) = P.attach' (P.other' i) := by
  apply toGraph_isLink_iff.mp
  rw [← h]
  exact P.isLink_edgeMap_attach i

noncomputable def chosenQInc (h : P.toGraph = Q.toGraph) (i : I(P)) : I(Q) :=
  (isLink_transfer h i).choose

lemma chosenQInc_spec (h : P.toGraph = Q.toGraph) (i : I(P)) :
    Q.edgeMap' (chosenQInc h i) = P.edgeMap' i ∧ Q.attach' (chosenQInc h i) = P.attach' i ∧
    Q.attach' (Q.other' (chosenQInc h i)) = P.attach' (P.other' i) :=
  (isLink_transfer h i).choose_spec

noncomputable def incMap (h : P.toGraph = Q.toGraph) (i : I(P)) : I(Q) :=
  if i = chosenInc P (P.edgeMap'_mem i) then
    chosenQInc h (chosenInc P (P.edgeMap'_mem i))
  else Q.other' (chosenQInc h (chosenInc P (P.edgeMap'_mem i)))

lemma incMap_chosenInc (h : P.toGraph = Q.toGraph) {e : E} (he : e ∈ P.edgeSet) :
    incMap h (chosenInc P he) = chosenQInc h (chosenInc P he) := by
  unfold incMap
  split_ifs with hi
  · congr 1
    exact chosenInc_repr P he
  exact (hi (chosenInc_repr P he).symm).elim

lemma incMap_chosenInc_other (h : P.toGraph = Q.toGraph) {e : E} (he : e ∈ P.edgeSet) :
    incMap h (P.other' (chosenInc P he)) = Q.other' (chosenQInc h (chosenInc P he)) := by
  unfold incMap
  have hp := chosenInc_repr_other P he
  have hne : P.other' (chosenInc P he) ≠
      chosenInc P (P.edgeMap'_mem (P.other' (chosenInc P he))) := by
    rw [hp]
    exact P.other'_ne _
  split_ifs with hi
  · exact (hne hi).elim
  rw [hp]

lemma incMap_edge (h : P.toGraph = Q.toGraph) (i : I(P)) :
    Q.edgeMap' (incMap h i) = P.edgeMap' i := by
  unfold incMap
  split_ifs
  · rw [(chosenQInc_spec h _).1, chosenInc_edge]
  rw [Q.edgeMap'_other', (chosenQInc_spec h _).1, chosenInc_edge]

lemma incMap_vertex (h : P.toGraph = Q.toGraph) (i : I(P)) :
    Q.attach' (incMap h i) = P.attach' i := by
  obtain hi | hi := eq_chosenInc_or_other P i
  · rw [hi, incMap_chosenInc, (chosenQInc_spec h _).2.1]
  rw [hi, incMap_chosenInc_other, (chosenQInc_spec h _).2.2]

lemma incMap_injective (h : P.toGraph = Q.toGraph) : Injective (incMap h) := by
  intro i j hij
  have heij : P.edgeMap' i = P.edgeMap' j := by
    rw [← incMap_edge h i, hij, incMap_edge h j]
  have hp0 : chosenInc P (P.edgeMap'_mem i) = chosenInc P (P.edgeMap'_mem j) :=
    chosenInc_congr P _ _ heij
  obtain hi | hi := eq_chosenInc_or_other P i <;> obtain hj | hj := eq_chosenInc_or_other P j
  · rw [hi, hj, hp0]
  · rw [hi, incMap_chosenInc, hj, incMap_chosenInc_other, hp0] at hij
    exact False.elim <| (Q.other'_ne (chosenQInc h (chosenInc P (P.edgeMap'_mem i))))
      (by convert hij.symm)
  · rw [hi, incMap_chosenInc_other, hj, incMap_chosenInc, hp0] at hij
    exact False.elim <| (Q.other'_ne (chosenQInc h (chosenInc P (P.edgeMap'_mem i))))
      (by convert hij)
  rw [hi, hj, hp0]

lemma incMap_surjective (h : P.toGraph = Q.toGraph) : Surjective (incMap h) := by
  intro k
  have heP : Q.edgeMap' k ∈ P.edgeSet :=
    (edgeSet_eq_of_toGraph_eq h).symm ▸ Q.edgeMap'_mem k
  let p0 := chosenInc P heP
  let q0 := chosenQInc h p0
  have hq0e : Q.edgeMap' q0 = Q.edgeMap' k := by
    rw [(chosenQInc_spec h p0).1, chosenInc_edge]
  obtain hk | hk := (GraphLike.edgeMap'_val_eq_iff q0 k).1 hq0e
  · refine ⟨p0, ?_⟩
    rw [incMap_chosenInc]
    exact hk.symm
  refine ⟨P.other' p0, ?_⟩
  rw [incMap_chosenInc_other]
  exact hk.symm

noncomputable def equivOfToGraphEq (h : P.toGraph = Q.toGraph) : P.Equiv Q where
  vertexSet_eq := vertexSet_eq_of_toGraph_eq h
  incEquiv := _root_.Equiv.ofBijective (incMap h) ⟨incMap_injective h, incMap_surjective h⟩
  edge_eq := fun i ↦ incMap_edge h i
  vertex_eq := fun i ↦ incMap_vertex h i

/-- Two pseudographs forget to the same coarse graph exactly when they differ by an incidence
relabelling. -/
theorem nonempty_equiv_iff_toGraph_eq (P : Pseudograph V I E) (Q : Pseudograph V J E) :
    Nonempty (P.Equiv Q) ↔ P.toGraph = Q.toGraph :=
  ⟨fun ⟨F⟩ ↦ F.toGraph_eq, fun h ↦ ⟨equivOfToGraphEq h⟩⟩

@[deprecated nonempty_equiv_iff_toGraph_eq +typeChanged (since := "2026-08-20")]
theorem incidenceRel_iff_toGraph_eq (P : Pseudograph V I E) (Q : Pseudograph V J E) :
    IncidenceRel P Q ↔ P.toGraph = Q.toGraph :=
  nonempty_equiv_iff_toGraph_eq P Q

/-- The literal incidence quotient is equivalent to the current `Graph`. -/
theorem quotientToGraph_injective : Injective (quotientToGraph (V := V) (E := E)) := by
  intro a b hab
  induction a using Quotient.inductionOn with | _ P =>
  induction b using Quotient.inductionOn with | _ Q =>
  exact Quotient.sound <| (nonempty_equiv_iff_toGraph_eq P.2 Q.2).2 hab

theorem quotientToGraph_surjective : Surjective (quotientToGraph (V := V) (E := E)) :=
  fun G ↦ ⟨Quotient.mk _ ⟨_, ofGraph G⟩, toGraph_ofGraph G⟩

noncomputable def quotientGraphEquivCurrentGraph : QuotientGraph V E ≃ Graph V E :=
  Equiv.ofBijective quotientToGraph ⟨quotientToGraph_injective, quotientToGraph_surjective⟩

end

/-! ## Lifting embeddings to chosen presentations -/

noncomputable section

open Classical Graph

universe uV uE uV' uE'

variable {V : Type uV} {E : Type uE} {V' : Type uV'} {E' : Type uE'} {G : Graph V E}
  {H : Graph V' E'}

/-- Same-Boolean incidence in the target chosen pseudograph. Implementation of
`ofGraphIsoEmbedding`; not a caller-facing constructor. -/
def incMapUnflipped (F : G.Emb H) (i : I(ofGraph G)) : I(ofGraph H) :=
    ⟨ULift.up (F.edgeMap i.val.down.1, i.val.down.2), mem_univ _⟩

/-- Incidence map of a coarse embedding, flipping when chosen endpoint orderings disagree. -/
noncomputable def incMapOfGraphEmb (F : G.Emb H) :
    I(ofGraph G) → I(ofGraph H) := fun i ↦
    let j := incMapUnflipped F i
    let vH := F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩
    if (ofGraph H).attach' j = vH.1 then j else (ofGraph H).other' j

lemma incMapOfGraphEmb_eq_ite (F : G.Emb H) (i : I(ofGraph G)) :
    incMapOfGraphEmb F i =
      if (ofGraph H).attach' (incMapUnflipped F i) =
            (F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩).1 then
        incMapUnflipped F i
      else (ofGraph H).other' (incMapUnflipped F i) :=
  rfl

lemma incMapUnflipped_edge (F : G.Emb H) (i : I(ofGraph G)) :
    (ofGraph H).edgeMap' (incMapUnflipped F i) = (F.edgeMap i.val.down.1).1 :=
  rfl

lemma incMapUnflipped_other (F : G.Emb H) (i : I(ofGraph G)) :
    incMapUnflipped F ((ofGraph G).other' i) = (ofGraph H).other' (incMapUnflipped F i) :=
  rfl

lemma isLink_map_unflipped (F : G.Emb H) (i : I(ofGraph G)) :
    H.IsLink ((ofGraph H).edgeMap' (incMapUnflipped F i))
      (F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩).1
      (F.vertMap ⟨(ofGraph G).attach' ((ofGraph G).other' i),
            (ofGraph G).attach'_mem ((ofGraph G).other' i)⟩).1 :=
  F.map_isLink (e := i.val.down.1)
    (x := ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩)
    (y := ⟨(ofGraph G).attach' ((ofGraph G).other' i),
      (ofGraph G).attach'_mem ((ofGraph G).other' i)⟩)
    (ofGraph_isLink G i)

lemma incMapUnflipped_attach_iff (F : G.Emb H) (i : I(ofGraph G)) :
    (ofGraph H).attach' (incMapUnflipped F i) =
        (F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩).1 ↔
      (ofGraph H).attach' ((ofGraph H).other' (incMapUnflipped F i)) =
        (F.vertMap
            ⟨(ofGraph G).attach' ((ofGraph G).other' i),
              (ofGraph G).attach'_mem ((ofGraph G).other' i)⟩).1 := by
  have hH := ofGraph_isLink H (incMapUnflipped F i)
  have hF := isLink_map_unflipped F i
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hH.eq_and_eq_or_eq_and_eq hF
  · constructor <;> intro <;> simp_all
  · constructor
    · intro h
      exact h2.trans (h.symm.trans h1)
    · intro h
      exact h1.trans (h.symm.trans h2)

lemma incMapOfGraphEmb_edge (F : G.Emb H) (i : I(ofGraph G)) :
    (ofGraph H).edgeMap' (incMapOfGraphEmb F i) = (F.edgeMap i.val.down.1).1 := by
  rw [incMapOfGraphEmb_eq_ite]
  split_ifs
  · exact incMapUnflipped_edge F i
  · rw [Pseudograph.edgeMap'_other', incMapUnflipped_edge]

lemma incMapOfGraphEmb_attach (F : G.Emb H) (i : I(ofGraph G)) :
    (ofGraph H).attach' (incMapOfGraphEmb F i) =
      (F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩).1 := by
  rw [incMapOfGraphEmb_eq_ite]
  split_ifs with hif
  · exact hif
  · have hH := ofGraph_isLink H (incMapUnflipped F i)
    have hF := isLink_map_unflipped F i
    obtain ⟨hatt, -⟩ | ⟨-, hsw⟩ := hH.eq_and_eq_or_eq_and_eq hF
    · exact (hif hatt).elim
    · exact hsw

lemma incMapOfGraphEmb_other (F : G.Emb H) (i : I(ofGraph G)) :
    incMapOfGraphEmb F ((ofGraph G).other' i) = (ofGraph H).other' (incMapOfGraphEmb F i) := by
  rw [incMapOfGraphEmb_eq_ite, incMapOfGraphEmb_eq_ite, incMapUnflipped_other]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ((incMapUnflipped_attach_iff F i).mpr h1)).elim
  · exact (h1 ((incMapUnflipped_attach_iff F i).mp h2)).elim
  · rfl

lemma incMapOfGraphEmb_injective (F : G.Emb H) : Injective (incMapOfGraphEmb F) := by
  intro i i' hij
  have he1 : i.val.down.1 = i'.val.down.1 :=
    F.edgeMap_injective <| Subtype.ext <|
      (incMapOfGraphEmb_edge F i).symm.trans <|
      (congrArg (ofGraph H).edgeMap' hij).trans (incMapOfGraphEmb_edge F i')
  obtain hb | hb := eq_or_ne i.val.down.2 i'.val.down.2
  · exact Subtype.ext <| ULift.ext (Prod.ext he1 hb)
  have hi' : i' = (ofGraph G).other' i :=
    Subtype.ext <| ULift.ext <| Prod.ext he1.symm (Bool.eq_not_iff.2 hb.symm)
  rw [hi', incMapOfGraphEmb_other] at hij
  exact ((ofGraph H).other'_ne _).elim hij.symm

/-- Transport `E(G)` along `ofGraph_edgeSet`. -/
def edgeEmbeddingOfGraphEmb (F : G.Emb H) : E(ofGraph G) ↪ E(ofGraph H) :=
  (Set.equivOfEq (ofGraph_edgeSet G)).toEmbedding.trans <|
    F.edgeEmbedding.trans (Set.equivOfEq (ofGraph_edgeSet H)).symm.toEmbedding

lemma edgeEmbeddingOfGraphEmb_val (F : G.Emb H) (e : E(ofGraph G)) :
    (edgeEmbeddingOfGraphEmb F e).1 =
      (F.edgeMap ((Set.equivOfEq (ofGraph_edgeSet G)) e)).1 :=
  rfl

/-- Lift a coarse graph embedding to a heterogeneous embedding of the chosen pseudographs. -/
noncomputable def ofGraphIsoEmbedding (F : G.Emb H) :
    HypergraphLike.Emb (ofGraph G) (ofGraph H) := by
  let f : HypergraphLike.IncEmb (ofGraph G) (ofGraph H) :=
    HypergraphLike.IncEmb.ofEmbeddings F.vertEmbedding
      ⟨incMapOfGraphEmb F, incMapOfGraphEmb_injective F⟩ (edgeEmbeddingOfGraphEmb F)
      (fun i ↦ Subtype.ext (incMapOfGraphEmb_attach F i))
      (fun i ↦ Subtype.ext (incMapOfGraphEmb_edge F i))
      (fun i _ ↦ (incMapOfGraphEmb F i).property)
      (fun i _ ↦ (incMapOfGraphEmb F i).property)
  exact HypergraphLike.Emb.ofIncEmb f f.isLocallySurjective

lemma incMapOfGraphEmb_down_fst (F : G.Emb H) (i : I(ofGraph G)) :
    (incMapOfGraphEmb F i).val.down.1 = F.edgeMap i.val.down.1 := by
  rw [incMapOfGraphEmb_eq_ite]
  split_ifs <;> rfl

lemma incMapOfGraphEmb_toEmb_leftInverse (F : Graph.Iso G H) :
    Function.LeftInverse (incMapOfGraphEmb F.symm.toEmb) (incMapOfGraphEmb F.toEmb) := by
  intro i
  have hi : incMapUnflipped F.symm.toEmb (incMapUnflipped F.toEmb i) = i :=
    Subtype.ext <| ULift.ext <| Prod.ext (F.edgeMap_leftInverse i.val.down.1) rfl
  have hv : (ofGraph G).attach' i =
        (F.symm.vertMap ⟨(ofGraph H).attach' (incMapUnflipped F.toEmb i),
          (ofGraph H).attach'_mem _⟩).1 ↔
      (ofGraph H).attach' (incMapUnflipped F.toEmb i) =
        (F.vertMap ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩).1 := by
    constructor
    · intro h
      have h' := congrArg F.vertMap
        (show ⟨(ofGraph G).attach' i, (ofGraph G).attach'_mem i⟩ = _ from Subtype.ext h)
      simpa [Graph.Iso.symm] using (congrArg Subtype.val h').symm
    · intro h
      have h' := congrArg F.invVertMap
        (show ⟨(ofGraph H).attach' (incMapUnflipped F.toEmb i),
          (ofGraph H).attach'_mem _⟩ = _ from Subtype.ext h)
      simpa [Graph.Iso.symm] using (congrArg Subtype.val h').symm
  rw [incMapOfGraphEmb_eq_ite F.toEmb]
  split_ifs with h
  · rw [incMapOfGraphEmb_eq_ite, hi, ite_eq_left (hv.mpr h)]
  · rw [incMapOfGraphEmb_other, incMapOfGraphEmb_eq_ite, hi,
      ite_eq_right (mt hv.mp h)]
    exact GraphLike.other'_other' i

lemma incMapOfGraphEmb_toEmb_rightInverse (F : Graph.Iso G H) :
    Function.RightInverse (incMapOfGraphEmb F.symm.toEmb) (incMapOfGraphEmb F.toEmb) :=
  incMapOfGraphEmb_toEmb_leftInverse F.symm

/-- The incidence equivalence underlying `isoOfGraph`. -/
noncomputable def incidenceEquivOfGraphIso (F : Graph.Iso G H) :
    I(ofGraph G) ≃ I(ofGraph H) where
  toFun := incMapOfGraphEmb F.toEmb
  invFun := incMapOfGraphEmb F.symm.toEmb
  left_inv := incMapOfGraphEmb_toEmb_leftInverse F
  right_inv := incMapOfGraphEmb_toEmb_rightInverse F

noncomputable def vertexEquivOfGraphIso (F : Graph.Iso G H) :
    V(ofGraph G) ≃ V(ofGraph H) :=
  (Set.equivOfEq (ofGraph_vertexSet G)).trans <|
    F.vertEquiv.trans (Set.equivOfEq (ofGraph_vertexSet H)).symm

noncomputable def edgeEquivOfGraphIso (F : Graph.Iso G H) :
    E(ofGraph G) ≃ E(ofGraph H) :=
  (Set.equivOfEq (ofGraph_edgeSet G)).trans <|
    F.edgeEquiv.trans (Set.equivOfEq (ofGraph_edgeSet H)).symm

/-- Lift a graph isomorphism to an isomorphism of the chosen pseudographs.

This is `ofGraphIsoEmbedding F.toEmb` with the inverse supplied by `F.symm`. -/
noncomputable def isoOfGraph (F : Graph.Iso G H) : HypergraphLike.Iso (ofGraph G) (ofGraph H) :=
  HypergraphLike.Iso.ofEquivs (vertexEquivOfGraphIso F) (incidenceEquivOfGraphIso F)
    (edgeEquivOfGraphIso F)
    (fun i ↦ Subtype.ext (incMapOfGraphEmb_attach F.toEmb i))
    (fun i ↦ Subtype.ext (incMapOfGraphEmb_edge F.toEmb i))
    (fun i ↦ iff_of_true (incMapOfGraphEmb F.toEmb i).property i.property)
    (fun i ↦ iff_of_true (incMapOfGraphEmb F.toEmb i).property i.property)

lemma incMapOfGraphEmb_ofLe {G H : Graph V E} (h : H ≤ G) (i : I(ofGraph H)) :
    incMapOfGraphEmb (Emb.ofLe h) i =
      if (ofGraph G).attach' (incMapUnflipped (Emb.ofLe h) i) = (ofGraph H).attach' i then
        incMapUnflipped (Emb.ofLe h) i
      else (ofGraph G).other' (incMapUnflipped (Emb.ofLe h) i) := by
  rw [incMapOfGraphEmb_eq_ite]
  rfl

lemma incMapUnflipped_ofLe_comp {G H K : Graph V E} (hHK : K ≤ H) (hHG : H ≤ G)
    (i : I(ofGraph K)) :
    incMapUnflipped (Emb.ofLe hHG) (incMapUnflipped (Emb.ofLe hHK) i) =
      incMapUnflipped (Emb.ofLe (hHK.trans hHG)) i := by
  refine Subtype.ext <| ULift.ext (Prod.ext ?_ rfl)
  apply Subtype.ext
  calc
    ((Emb.ofLe hHG).edgeMap (incMapUnflipped (Emb.ofLe hHK) i).val.down.1).1 =
        (incMapUnflipped (Emb.ofLe hHK) i).val.down.1.1 :=
      rfl
    _ = ((Emb.ofLe hHK).edgeMap i.val.down.1).1 := rfl
    _ = i.val.down.1.1 := rfl
    _ = ((Emb.ofLe (hHK.trans hHG)).edgeMap i.val.down.1).1 := rfl

end

end Pseudograph
