module

public import Matroid.GraphTheory.Graph.Walk.Path
import all Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Delete
public import Matroid.GraphTheory.Graph.Map


@[expose] public section

open Set Function Nat WList

variable {α β ι ι' : Type*} {G H K : Graph α β} {s t u v x x₁ x₂ y y₁ y₂ z : α} {n m : ℕ}
  {e e' f g : β} {U V S S' T T' X Y : Set α} {F F' R R': Set β} {C W P Q : WList α β}

namespace Graph

/-! ### Connectivity between two vertices -/

def ConnBetween (G : Graph α β) (x y : α) : Prop :=
  ∃ w : WList α β, G.IsWalk w ∧ w.first = x ∧ w.last = y

@[grind →]
lemma ConnBetween.refl (hx : x ∈ V(G)) : G.ConnBetween x x :=
  ⟨nil x, by simpa, rfl, rfl⟩

@[symm]
lemma ConnBetween.symm (h : G.ConnBetween x y) : G.ConnBetween y x := by
  obtain ⟨w, hw, hx, hy⟩ := h
  exact ⟨w.reverse, hw.reverse, by simpa, by simpa⟩

instance : Std.Symm G.ConnBetween where
  symm _ _ := ConnBetween.symm

lemma connBetween_comm : G.ConnBetween x y ↔ G.ConnBetween y x :=
  ⟨ConnBetween.symm, ConnBetween.symm⟩

@[grind →]
lemma ConnBetween.left_mem (hxy : G.ConnBetween x y) : x ∈ V(G) :=
  let ⟨_, hw, hx, _⟩ := hxy
  hx ▸ hw.first_mem

@[grind →]
lemma ConnBetween.right_mem (hxy : G.ConnBetween x y) : y ∈ V(G) :=
  hxy.symm.left_mem

lemma ConnBetween.trans (hxy : G.ConnBetween x y) (hyz : G.ConnBetween y z) :
    G.ConnBetween x z := by
  obtain ⟨w₁, hw₁, rfl, rfl⟩ := hxy
  obtain ⟨w₂, hw₂, heq, rfl⟩ := hyz
  exact ⟨w₁.append w₂, hw₁.append hw₂ heq.symm, by simp [heq], by simp⟩

instance : IsTrans _ G.ConnBetween where
  trans _ _ _ := ConnBetween.trans

@[simp]
lemma connBetween_self : G.ConnBetween x x ↔ x ∈ V(G) :=
  ⟨ConnBetween.left_mem, ConnBetween.refl⟩

@[grind →]
lemma Adj.connBetween (h : G.Adj x y) : G.ConnBetween x y :=
  ⟨cons x h.choose (nil y), by simp [h.choose_spec, h.right_mem], by simp, by simp⟩

lemma connBetween_eq_transGen (G : Graph α β) :
    G.ConnBetween = Relation.TransGen (fun x y ↦ (x = y ∧ x ∈ V(G)) ∨ G.Adj x y) := by
  ext x y
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    induction hw with
    | @nil x hx =>
      simp only [nil_first, nil_last]
      exact .single <| .inl ⟨rfl, hx⟩
    | @cons x e w hw h ih =>
      simp only [first_cons, last_cons]
      exact .trans (.single (.inr h.adj)) ih
  induction h with
  | @single a h =>
    obtain ⟨rfl, ha⟩ | hxa := h
    · simpa
    exact hxa.connBetween
  | @tail a b c h ih =>
    obtain ⟨rfl , -⟩ | hab := h
    · assumption
    exact ih.trans hab.connBetween

@[grind →]
lemma IsLink.connBetween (h : G.IsLink e x y) : G.ConnBetween x y :=
  h.adj.connBetween

lemma ConnBetween.mono (hle : H ≤ G) (h : H.ConnBetween x y) : G.ConnBetween x y := by
  obtain ⟨W, hW, rfl, rfl⟩ := h
  use W, hW.of_le hle

lemma ConnBetween.exists_isPath (h : G.ConnBetween x y) :
    ∃ P, G.IsPath P ∧ P.first = x ∧ P.last = y := by
  classical
  obtain ⟨W, hW, rfl, rfl⟩ := h
  exact ⟨W.dedup, by simp [hW.dedup]⟩

lemma connBetween_iff_exists_isPath :
    G.ConnBetween x y ↔ ∃ P, G.IsPath P ∧ P.first = x ∧ P.last = y :=
  ⟨fun h ↦ h.exists_isPath, fun ⟨P, hP, hPf, hPl⟩ ↦ ⟨P, hP.isWalk, hPf, hPl⟩⟩

@[simp, grind =>]
lemma not_connBetween_of_left_not_mem (hx : x ∉ V(G)) : ¬ G.ConnBetween x y :=
  (hx ·.left_mem)

@[simp, grind =>]
lemma not_connBetween_of_right_not_mem (hy : y ∉ V(G)) : ¬ G.ConnBetween x y :=
  (hy ·.right_mem)

lemma IsWalk.connBetween_of_mem_of_mem (hW : G.IsWalk W) (hx : x ∈ W) (hy : y ∈ W) :
    G.ConnBetween x y := by
  suffices aux : ∀ ⦃z⦄, z ∈ W → G.ConnBetween z W.last from (aux hx).trans (aux hy).symm
  clear hx hy
  intro z hz
  induction hW generalizing z with
  | nil => simp_all
  | cons hW h ih =>
    obtain rfl | hz := by simpa only [mem_cons_iff] using hz
    · exact h.connBetween.trans <| by simpa only [last_cons] using ih <| by simp
    simpa using ih hz

lemma IsWalk.connBetween_first_last (hW : G.IsWalk W) : G.ConnBetween W.first W.last :=
  hW.connBetween_of_mem_of_mem (by simp) <| by simp

lemma connBetween_induce_iff {X : Set α} (hx : x ∈ V(G)) :
    G[X].ConnBetween x y ↔ ∃ P, G.IsPath P ∧ P.first = x ∧ P.last = y ∧ V(P) ⊆ X := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨P, hP, rfl, rfl⟩ := h.exists_isPath
    refine ⟨P, ?_, rfl, rfl, hP.vertexSet_subset⟩
    cases P with
    | nil => simpa
    | cons u e W =>
      rw [isPath_induce_iff' (by simp)] at hP
      exact hP.1
  rintro ⟨P, h, rfl, rfl, hPX⟩
  cases P with
  | nil => simpa using hPX
  | cons u e W =>
    apply IsWalk.connBetween_first_last
    rw [isWalk_induce_iff' (by simp)]
    simp_all only [cons_isPath_iff, first_cons, cons_vertexSet, cons_isWalk_iff, true_and, and_true]
    exact h.2.1.isWalk

lemma IsComplete.connBetween (h : G.IsComplete) (hs : s ∈ V(G)) (ht : t ∈ V(G)) :
    G.ConnBetween s t := by
  obtain rfl | hne := eq_or_ne s t
  · simp [hs]
  exact (h s hs t ht hne).connBetween

lemma ConnBetween.isClosedSubgraph (h : G.ConnBetween x y) (hle : H ≤c G) (hx : x ∈ V(H)) :
    H.ConnBetween x y := by
  obtain ⟨W, hW, rfl, rfl⟩ := h
  use W, hW.isWalk_isClosedSubgraph_of_first_mem hle hx

lemma connBetween_iff_of_edgeless (h : E(G) = ∅) : G.ConnBetween x y ↔ x ∈ V(G) ∧ x = y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨W, hW, rfl, rfl⟩ := h
    match W with
    | .nil u => simp_all
    | .cons u e w => simp_all
  obtain ⟨hx, rfl⟩ := h
  exact ConnBetween.refl hx

lemma Isolated.connBetween_iff_eq (hisol : G.Isolated x) : G.ConnBetween x y ↔ x = y := by
  refine ⟨?_, fun hxy ↦ hxy ▸ ConnBetween.refl hisol.mem⟩
  rintro ⟨W, hW, rfl, rfl⟩
  exact hisol.eq_last_of_mem hW first_mem

lemma connBetween_iff_reflTransGen_adj :
    G.ConnBetween x y ↔ x ∈ V(G) ∧ Relation.ReflTransGen G.Adj x y := by
  refine ⟨fun h ↦ ⟨h.left_mem, ?_⟩, ?_⟩
  · obtain ⟨W, hW, rfl, rfl⟩ := h
    induction hW with
    | nil => exact .refl
    | cons _hW h ih => exact .head h.adj ih
  rintro ⟨hx, h⟩
  induction h with
  | refl => exact ConnBetween.refl hx
  | tail _h hadj ih => exact ih.trans hadj.connBetween

lemma connBetween_map_iff_of_injOn {α' : Type*} {φ : α → α'} (hφ : InjOn φ V(G))
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) : (G.map φ).ConnBetween (φ x) (φ y) ↔ G.ConnBetween x y := by
  have : Nonempty α := ⟨x⟩
  refine ⟨fun ⟨w, hw, hwx, hwy⟩ ↦ ?_, fun ⟨w, hw, hwx, hwy⟩ ↦ ?_⟩
  · simpa [hwx, hwy, hφ.leftInvOn_invFunOn.eq hx, hφ.leftInvOn_invFunOn.eq hy] using
      (hw.map_invFunOn hφ).connBetween_first_last
  simpa [hwx, hwy] using (hw.map φ).connBetween_first_last

lemma connBetween_map_iff_of_injective {α' : Type*} {φ : α → α'} (hφ : Injective φ) :
    (G.map φ).ConnBetween (φ x) (φ y) ↔ G.ConnBetween x y := by
  by_cases! hx : x ∉ V(G)
  · exact iff_of_false (fun h ↦ hx (hφ.mem_set_image.1 h.left_mem)) fun h ↦ hx h.left_mem
  by_cases! hy : y ∉ V(G)
  · exact iff_of_false (fun h ↦ hy (hφ.mem_set_image.1 h.right_mem)) fun h ↦ hy h.right_mem
  rw [connBetween_map_iff_of_injOn hφ.injOn hx hy]

@[simp]
lemma connBetween_edgeMap_iff {β' : Type*} {φ : β → β'} {hφ} {x y : α} :
    (G.edgeMap φ hφ).ConnBetween x y ↔ G.ConnBetween x y := by
  simp [connBetween_eq_transGen]

/-! ### Separators between two vertices -/

structure IsSepBetween (G : Graph α β) (s t : α) (C : Set α) : Prop where
  subset : C ⊆ V(G)
  left_not_mem : s ∉ C
  right_not_mem : t ∉ C
  not_connBetween : ¬ (G - C).ConnBetween s t

attribute [simp] IsSepBetween.subset IsSepBetween.left_not_mem IsSepBetween.right_not_mem
  IsSepBetween.not_connBetween

@[symm]
lemma IsSepBetween.symm (hX : G.IsSepBetween s t X) : G.IsSepBetween t s X := by
  refine ⟨hX.subset, hX.right_not_mem, hX.left_not_mem, ?_⟩
  simpa [connBetween_comm] using hX.not_connBetween

instance : Std.Symm (G.IsSepBetween · · X) where
  symm _ _ := IsSepBetween.symm

lemma not_isSepBetween_self (hs : s ∈ V(G)) : ¬ G.IsSepBetween s s X := by
  refine fun hX ↦ hX.not_connBetween <| ConnBetween.refl ?_
  simp [vertexSet_deleteVerts, hs, hX.left_not_mem]

lemma IsLink.not_isSepBetween (he : G.IsLink e s t) : ¬ G.IsSepBetween s t X := by
  refine fun hX ↦ hX.not_connBetween <| Adj.connBetween <| ?_
  simpa [deleteVerts_adj_iff, hX.left_not_mem, hX.right_not_mem] using he.adj

lemma Adj.not_isSepBetween (h : G.Adj s t) : ¬ G.IsSepBetween s t X := by
  refine fun hX ↦ hX.not_connBetween <| Adj.connBetween <| ?_
  simpa [deleteVerts_adj_iff, hX.left_not_mem, hX.right_not_mem] using h

theorem isSepBetween_empty (h : ¬ G.ConnBetween s t) : G.IsSepBetween s t ∅ := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  simpa using h

lemma IsSepBetween.of_le (hX : G.IsSepBetween s t X) (hle : H ≤ G) :
    H.IsSepBetween s t (V(H) ∩ X) := by
  refine ⟨inter_subset_left, by simp [hX.left_not_mem], by simp [hX.right_not_mem], ?_⟩
  have : ¬ (H - X).ConnBetween s t :=
    mt (ConnBetween.mono (by gcongr)) hX.not_connBetween
  simpa [deleteVerts_vertexSet_inter] using this

lemma IsWalk.not_disjoint_isSepBetween (hW : G.IsWalk W) (hX : G.IsSepBetween W.first W.last X) :
    ¬ Disjoint V(W) X := by
  by_contra hc
  apply hX.not_connBetween
  use W, hW.deleteVerts hc

lemma IsWalk.exists_mem_isSepBetween (hW : G.IsWalk W) (hX : G.IsSepBetween W.first W.last X) :
    ∃ x ∈ V(W), x ∈ X := by
  have := hW.not_disjoint_isSepBetween (X := X) hX
  rwa [not_disjoint_iff] at this

lemma IsComplete.not_isSepBetween (h : G.IsComplete) (hs : s ∈ V(G)) (ht : t ∈ V(G)) :
    ¬ G.IsSepBetween s t X := by
  refine fun hX ↦ hX.not_connBetween <| ?_
  obtain rfl | hne := eq_or_ne s t
  · exact ConnBetween.refl (by simp [vertexSet_deleteVerts, hs, hX.left_not_mem])
  apply Adj.connBetween
  exact (G.deleteVerts_adj_iff X).2 ⟨h s hs t ht hne, hX.left_not_mem, hX.right_not_mem⟩

theorem isSepBetween_of_not_adj (hne : s ≠ t) (hnst : ¬ G.Adj s t) :
    G.IsSepBetween s t (V(G) \ {s, t}) := by
  refine ⟨sdiff_subset, by simp, by simp, ?_⟩
  contrapose hnst
  obtain ⟨W, hW, rfl, rfl⟩ := hnst.exists_isPath
  match W with
  | .nil u => simp at hne
  | .cons u e (nil v) =>
    simp only [first_cons, last_cons, nil_last, cons_isPath_iff, nil_first, deleteVerts_isLink_iff,
      mem_sdiff, mem_insert_iff, mem_singleton_iff, true_or, not_true_eq_false, and_false,
      not_false_eq_true, or_true, and_self, and_true, nil_isPath_iff, vertexSet_deleteVerts,
      sdiff_sdiff_right_self, mem_inter_iff, mem_nil_iff] at hW ⊢
    use e, hW.1
  | cons u e (cons v f w) =>
    simp_all only [first_cons, last_cons, ne_eq, cons_isPath_iff, isPath_deleteVerts_iff,
      deleteVerts_isLink_iff, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, not_and,
      not_not, or_false, not_true_eq_false, and_false, not_false_eq_true, true_and, mem_cons_iff]
    obtain ⟨⟨huv, -⟩, ⟨⟨-, hvwl, -⟩, ⟨-, -⟩, -⟩, hne, -⟩ := hW
    obtain rfl := hvwl huv.right_mem (hne ·.symm)
    use e

theorem isSepBetween_of_deleteVerts (h : ¬ (G - X).ConnBetween s t) (hs : s ∉ X) (ht : t ∉ X) :
    G.IsSepBetween s t (V(G) ∩ X) := by
  refine ⟨inter_subset_left, by simp [hs], by simp [ht], ?_⟩
  simpa [deleteVerts_vertexSet_inter] using h

@[mk_iff]
structure IsEdgeCutBetween (G : Graph α β) (F : Set β) (s t : α) : Prop where
  subset_edgeSet : F ⊆ E(G)
  not_connBetween : ¬ (G ＼ F).ConnBetween s t

attribute [simp] IsEdgeCutBetween.subset_edgeSet IsEdgeCutBetween.not_connBetween

lemma not_isEdgeCutBetween_self (hs : s ∈ V(G)) : ¬ G.IsEdgeCutBetween F s s := by
  rintro ⟨-, h⟩
  simp [hs] at h

theorem isEdgeCutBetween_empty (h : ¬ G.ConnBetween s t) : G.IsEdgeCutBetween ∅ s t where
  subset_edgeSet := empty_subset _
  not_connBetween := by simpa

lemma IsEdgeCutBetween.of_le (hF : G.IsEdgeCutBetween F s t) (hle : H ≤ G) :
    H.IsEdgeCutBetween (E(H) ∩ F) s t where
  subset_edgeSet := inter_subset_left
  not_connBetween := by
    rw [edgeSet_deleteEdges_inter]
    exact mt (ConnBetween.mono (by gcongr)) hF.not_connBetween

lemma IsWalk.not_disjoint_isEdgeCutBetween (hW : G.IsWalk W)
    (hF : G.IsEdgeCutBetween F W.first W.last) : ¬ Disjoint E(W) F := by
  intro hc
  apply hF.not_connBetween
  use W, hW.deleteEdges hc

lemma IsWalk.exists_mem_isEdgeCutBetween (hW : G.IsWalk W)
    (hF : G.IsEdgeCutBetween F W.first W.last) : ∃ e ∈ E(W), e ∈ F := by
  have := hW.not_disjoint_isEdgeCutBetween hF
  rwa [not_disjoint_iff] at this

/-! ### Ensemble of paths between two vertices -/

def internallyDisjoint (s t : α) {ι : Type*} (f : ι → WList α β) : Prop :=
  Pairwise (fun i j => V(f i) ∩ V(f j) = {s, t})

structure PathEnsemble (G : Graph α β) (s t : α) (ι : Type*) where
  f : ι → WList α β
  isPath : ∀ i, G.IsPath (f i)
  first_eq : ∀ i, (f i).first = s
  last_eq : ∀ i, (f i).last = t

structure VertexEnsemble (G : Graph α β) (s t : α) (ι : Type*) extends PathEnsemble G s t ι where
  internallyDisjoint : internallyDisjoint s t f

def VertexEnsemble.edgeDisjoint (P : G.VertexEnsemble s t ι) : Prop :=
  Pairwise (Disjoint on WList.edgeSet on P.f)

lemma VertexEnsemble.eq_or_eq_of_mem {i j} (P : G.VertexEnsemble s t ι) (hxi : x ∈ V(P.f i))
    (hxj : x ∈ V(P.f j)) (hne : i ≠ j) : x = s ∨ x = t := by
  have := P.internallyDisjoint hne ▸ (show x ∈ V(P.f i) ∩ V(P.f j) by simp [hxi, hxj])
  simpa

@[simp]
lemma VertexEnsemble.ends_subset (P : G.VertexEnsemble s t ι) (i : ι) : {s, t} ⊆ V(P.f i) := by
  simp [pair_subset_iff, P.first_eq i ▸ first_mem, P.last_eq i ▸ last_mem]

@[simp]
lemma VertexEnsemble.vertexSet_inter (P : G.VertexEnsemble s t ι) {i j : ι} (hne : i ≠ j) :
    V(P.f i) ∩ V(P.f j) = {s, t} := P.internallyDisjoint hne

lemma VertexEnsemble.nonempty_of_ne (P : G.VertexEnsemble s t ι) (hne : s ≠ t) (i) :
    (P.f i).Nonempty := by
  by_contra!
  obtain hs := by simpa only [this.first_eq_last] using P.first_eq i
  obtain ht := by simpa only using P.last_eq i
  exact hne (hs.symm.trans ht)

lemma VertexEnsemble.nontrivial_of_not_adj (P : G.VertexEnsemble s t ι) (hne : s ≠ t)
    (hadj : ¬ G.Adj s t) (i) : (P.f i).Nontrivial := by
  generalize hi : P.f i = w
  match w with
  | .nil x =>
    obtain rfl := by simpa only [hi, nil_first] using P.first_eq i
    obtain rfl := by simpa only [hi, nil_last] using P.last_eq i
    simp at hne
  | .cons s e (nil t) =>
    obtain rfl := by simpa only [hi, first_cons] using P.first_eq i
    obtain rfl := by simpa only [hi, last_cons, nil_last] using P.last_eq i
    have : G.IsLink e s t ∧ t ∈ V(G) ∧ ¬s = t := by simpa [hi] using P.isPath i
    exact hadj ⟨e, this.1⟩ |>.elim
  | .cons s e (cons x e' w) => simp

@[simps (attr := grind =)]
def vertexEnsemble_empty (G : Graph α β) (s t : α) (ι : Type*) [h : IsEmpty ι] :
    G.VertexEnsemble s t ι where
  f _ := nil s
  isPath := (h.elim ·)
  first_eq := (h.elim ·)
  last_eq := (h.elim ·)
  internallyDisjoint := (h.elim ·)

@[simp]
lemma vertexEnsemble_empty_edgeDisjoint [h : IsEmpty ι] :
    (G.vertexEnsemble_empty s t ι).edgeDisjoint := by
  simp [VertexEnsemble.edgeDisjoint]

@[simps (attr := grind =)]
def vertexEnsemble_nil (G : Graph α β) (h : s ∈ V(G)) (ι : Type*) : G.VertexEnsemble s s ι where
  f _ := nil s
  isPath i := by simpa
  first_eq i := by simp
  last_eq i := by simp
  internallyDisjoint i j h := by simp

@[simp]
lemma vertexEnsemble_nil_edgeDisjoint (h : s ∈ V(G)) :
    (G.vertexEnsemble_nil h ι).edgeDisjoint :=
  fun _ _ _ ↦ by simp [vertexEnsemble_nil]

@[simps (attr := grind =)]
def IsLink.vertexEnsemble (ι : Type*) (h : G.IsLink e s t) (hne : s ≠ t) :
    G.VertexEnsemble s t ι where
  f _ := cons s e (nil t)
  isPath i := by simpa [h, h.right_mem]
  first_eq i := by simp
  last_eq i := by simp
  internallyDisjoint i j h := by simp

@[simps (attr := grind =)]
def IsPath.vertexEnsemble (h : G.IsPath P) : G.VertexEnsemble P.first P.last PUnit where
  f _ := P
  isPath i := h
  first_eq i := by simp
  last_eq i := by simp
  internallyDisjoint i j h := by simp at h

@[simp]
lemma IsPath.vertexEnsemble_edgeDisjoint (h : G.IsPath P) : (h.vertexEnsemble).edgeDisjoint :=
  fun _ _ hne ↦ (hne rfl).elim

@[simps (attr := grind =)]
def VertexEnsemble.comp (P : G.VertexEnsemble s t ι) (f : ι' ↪ ι) : G.VertexEnsemble s t ι' where
  f := P.f ∘ f
  isPath i := P.isPath (f i)
  first_eq i := P.first_eq (f i)
  last_eq i := P.last_eq (f i)
  internallyDisjoint i j h := P.internallyDisjoint (by simpa)

@[simp]
lemma VertexEnsemble.comp_edgeDisjoint {P : G.VertexEnsemble s t ι} (hP : P.edgeDisjoint)
    (f : ι' ↪ ι) : (P.comp f).edgeDisjoint := by
  rintro i j hne
  simp only [onFun, comp, comp_apply]
  exact hP (f.inj'.ne hne)

@[simps (attr := grind =)]
def VertexEnsemble.of_le (P : H.VertexEnsemble s t ι) (hle : H ≤ G) : G.VertexEnsemble s t ι where
  f := P.f
  isPath i := P.isPath i |>.of_le hle
  first_eq i := P.first_eq i
  last_eq i := P.last_eq i
  internallyDisjoint _ _ h := P.internallyDisjoint h

@[simp]
lemma VertexEnsemble.of_le_edgeDisjoint {P : H.VertexEnsemble s t ι} (hP : P.edgeDisjoint)
    (hle : H ≤ G) : (P.of_le hle).edgeDisjoint :=
  hP

/-- internal vertex set of a vertex ensemble -/
def VertexEnsemble.vertexSet (P : G.VertexEnsemble s t ι) : Set α :=
  (⋃ i, V(P.f i)) \ {s, t}

lemma VertexEnsemble.subset_vertexSet_of_mem (P : G.VertexEnsemble s t ι) (i : ι) :
    V(P.f i) \ {s, t} ⊆ P.vertexSet :=
  sdiff_subset_sdiff_left <| subset_iUnion (fun i ↦ V(P.f i)) i

@[simps (attr := grind =)]
def VertexEnsemble.sum (P : G.VertexEnsemble s t ι) (Q : G.VertexEnsemble s t ι')
    (h : Disjoint P.vertexSet Q.vertexSet) : G.VertexEnsemble s t (ι ⊕ ι') where
  f i := i.elim P.f Q.f
  isPath i := match i with
  | Sum.inl i => P.isPath i
  | Sum.inr i => Q.isPath i
  first_eq i := match i with
  | Sum.inl i => P.first_eq i
  | Sum.inr i => Q.first_eq i
  last_eq i := match i with
  | Sum.inl i => P.last_eq i
  | Sum.inr i => Q.last_eq i
  internallyDisjoint i j hne := match i, j with
  | Sum.inl i, Sum.inl j => P.internallyDisjoint (by simpa using hne)
  | Sum.inl i, Sum.inr j => by
    simp only
    have := h.mono (P.subset_vertexSet_of_mem i) (Q.subset_vertexSet_of_mem j)
    rw [disjoint_iff_inter_eq_empty, ← sdiff_inter_distrib_right, sdiff_eq_empty] at this
    apply this.antisymm
    simp only [subset_inter_iff]
    exact ⟨by simp [← P.first_eq i, first_mem, ← P.last_eq i, last_mem, pair_subset],
      by simp [← Q.first_eq j, first_mem, ← Q.last_eq j, last_mem, pair_subset]⟩
  | Sum.inr i, Sum.inl j => by
    simp only
    have := h.mono (P.subset_vertexSet_of_mem j) (Q.subset_vertexSet_of_mem i)
    rw [disjoint_iff_inter_eq_empty, ← sdiff_inter_distrib_right, sdiff_eq_empty,
      inter_comm] at this
    apply this.antisymm
    simp only [subset_inter_iff]
    exact ⟨by simp [← Q.first_eq i, first_mem, ← Q.last_eq i, last_mem, pair_subset],
      by simp [← P.first_eq j, first_mem, ← P.last_eq j, last_mem, pair_subset]⟩
  | Sum.inr i, Sum.inr j => Q.internallyDisjoint (by simpa using hne)

/-! ### Ensemble of edge-disjoint paths between two vertices -/

/-- An indexed family of `s`–`t` paths whose edge sets are pairwise disjoint. -/
structure EdgePathEnsemble (G : Graph α β) (s t : α) (ι : Type*) extends PathEnsemble G s t ι where
  edgeDisjoint : Pairwise (Disjoint on WList.edgeSet on f)

@[simps (attr := grind =)]
def edgePathEnsemble_empty (G : Graph α β) (s t : α) (ι : Type*) [h : IsEmpty ι] :
    G.EdgePathEnsemble s t ι where
  f := (h.elim ·)
  isPath := (h.elim ·)
  first_eq := (h.elim ·)
  last_eq := (h.elim ·)
  edgeDisjoint := (h.elim ·)

@[simps! (attr := grind =)]
def edgePathEnsemble_nil (G : Graph α β) (h : s ∈ V(G)) (ι : Type*) :
    G.EdgePathEnsemble s s ι where
  f _ := nil s
  isPath i := by simpa
  first_eq i := by simp
  last_eq i := by simp
  edgeDisjoint _ _ _ := by simp [WList.nil_edgeSet]

@[simps (attr := grind =)]
def IsPath.edgePathEnsemble (h : G.IsPath P) : G.EdgePathEnsemble P.first P.last PUnit where
  f _ := P
  isPath _ := h
  first_eq _ := by simp
  last_eq _ := by simp
  edgeDisjoint i j h := by simp at h

@[simps (attr := grind =)]
def EdgePathEnsemble.comp (P : G.EdgePathEnsemble s t ι) (g : ι' ↪ ι) :
    G.EdgePathEnsemble s t ι' where
  f := P.f ∘ g
  isPath i := P.isPath (g i)
  first_eq i := P.first_eq (g i)
  last_eq i := P.last_eq (g i)
  edgeDisjoint _ _ hne := P.edgeDisjoint (g.inj'.ne hne)

@[simps (attr := grind =)]
def EdgePathEnsemble.of_le (P : H.EdgePathEnsemble s t ι) (hle : H ≤ G) :
    G.EdgePathEnsemble s t ι where
  f := P.f
  isPath i := (P.isPath i).of_le hle
  first_eq i := P.first_eq i
  last_eq i := P.last_eq i
  edgeDisjoint _ _ hne := P.edgeDisjoint hne

def EdgePathEnsemble.ofVertexEnsemble (P : G.VertexEnsemble s t ι)
    (h : Set.Subsingleton {i : ι | ¬ (P.f i).Nontrivial}) : G.EdgePathEnsemble s t ι where
  f := P.f
  isPath i := P.isPath i
  first_eq i := P.first_eq i
  last_eq i := P.last_eq i
  edgeDisjoint i j hne := by
    simp only [onFun, disjoint_left, mem_edgeSet_iff]
    refine fun e hei hej => hne <| ?_
    obtain ⟨x, y, hxyi⟩ := exists_isLink_of_mem_edge hei
    have hxyG : G.IsLink e x y := (P.isPath i).isWalk.isLink_mono hxyi
    have hxyj : (P.f j).IsLink e x y := ((P.isPath j).isWalk.isLink_iff_isLink_of_mem hej).mpr hxyG
    exact h ((P.isPath i).not_nontrivial_of_isLink (P.first_eq i) (P.last_eq i) hxyi
      (P.eq_or_eq_of_mem hxyi.left_mem hxyj.left_mem hne)
      (P.eq_or_eq_of_mem hxyi.right_mem hxyj.right_mem hne))
      ((P.isPath j).not_nontrivial_of_isLink (P.first_eq j) (P.last_eq j) hxyj
      (P.eq_or_eq_of_mem hxyj.left_mem hxyi.left_mem hne.symm)
      (P.eq_or_eq_of_mem hxyj.right_mem hxyi.right_mem hne.symm))

/-! ### k-connectivity between two vertices -/

def ConnBetweenGE (G : Graph α β) (s t : α) (n : ℕ) : Prop :=
  ∀ ⦃C : Set α⦄, G.IsSepBetween s t C → n ≤ C.encard

/-- Minimum `C.encard` over vertex separators `C` between `s` and `t`, as an `ℕ∞`. -/
noncomputable def connectivityBetween (G : Graph α β) (s t : α) : ℕ∞ :=
  ⨅ C : {C : Set α // G.IsSepBetween s t C}, (C.val : Set α).encard

lemma le_connectivityBetween_iff {k : ℕ∞} (s t : α) : k ≤ G.connectivityBetween s t ↔
      ∀ ⦃C : Set α⦄, G.IsSepBetween s t C → k ≤ C.encard := by
  simp [connectivityBetween, le_iInf_iff, Subtype.forall]

lemma connBetweenGE_iff_le_connectivityBetween (s t : α) (n : ℕ) :
    G.ConnBetweenGE s t n ↔ (n : ℕ∞) ≤ G.connectivityBetween s t := by
  simp [ConnBetweenGE, le_connectivityBetween_iff]

@[simp]
lemma connBetweenGE_zero (G : Graph α β) (s t : α) : G.ConnBetweenGE s t 0 := by
  simp [ConnBetweenGE]

lemma ConnBetweenGE.anti_right (hle : n ≤ m) (h : G.ConnBetweenGE s t m) : G.ConnBetweenGE s t n :=
  fun _ hC ↦ le_trans (ENat.natCast_le_natCast.2 hle) (h hC)

@[symm]
lemma ConnBetweenGE.symm (h : G.ConnBetweenGE s t n) : G.ConnBetweenGE t s n :=
  fun _ hC ↦ h (hC.symm)

instance : Std.Symm (G.ConnBetweenGE · · n) where
  symm _ _ := ConnBetweenGE.symm

lemma connBetweenGE_comm : G.ConnBetweenGE s t n ↔ G.ConnBetweenGE t s n :=
  ⟨ConnBetweenGE.symm, ConnBetweenGE.symm⟩

@[simp]
lemma connBetweenGE_one_iff : G.ConnBetweenGE s t 1 ↔ G.ConnBetween s t := by
  refine ⟨fun h => ?_, fun h C hC => ?_⟩
  · by_contra hc
    simpa using h (isSepBetween_empty (G := G) (s := s) (t := t) hc)
  obtain ⟨w, hw, rfl, rfl⟩ := h
  obtain ⟨x, hxw, hxC⟩ := hw.exists_mem_isSepBetween hC
  simp only [cast_one, one_le_encard_iff_nonempty]
  use x, hxC

lemma ConnBetweenGE.left_mem (h : G.ConnBetweenGE s t n) (hn : n ≠ 0) : s ∈ V(G) := by
  have := h.anti_right (by omega : 1 ≤ n)
  rw [connBetweenGE_one_iff] at this
  exact this.left_mem

lemma ConnBetweenGE.right_mem (h : G.ConnBetweenGE s t n) (hn : n ≠ 0) : t ∈ V(G) := by
  have := h.anti_right (by omega : 1 ≤ n)
  rw [connBetweenGE_one_iff] at this
  exact this.right_mem

@[simp]
lemma connBetweenGE_self (hs : s ∈ V(G)) (n : ℕ) : G.ConnBetweenGE s s n :=
  fun _ hC => (not_isSepBetween_self (X := _) hs hC).elim

lemma IsLink.connBetweenGE (h : G.IsLink e s t) (n : ℕ) : G.ConnBetweenGE s t n :=
  fun _ hC => (h.not_isSepBetween hC).elim

lemma Adj.connBetweenGE (h : G.Adj s t) (n : ℕ) : G.ConnBetweenGE s t n :=
  fun _ hC => (h.not_isSepBetween hC).elim

lemma ConnBetweenGE.of_le (h : H.ConnBetweenGE s t n) (hle : H ≤ G) : G.ConnBetweenGE s t n := by
  intro C hC
  have hC' : H.IsSepBetween s t (V(H) ∩ C) := hC.of_le hle
  have := h (C := V(H) ∩ C) hC'
  exact this.trans <| encard_le_encard inter_subset_right

lemma IsComplete.connBetweenGE (h : G.IsComplete) (hs : s ∈ V(G)) (ht : t ∈ V(G)) (n : ℕ) :
    G.ConnBetweenGE s t n :=
  fun _ hC => (h.not_isSepBetween hs ht hC).elim

lemma connBetweenGE_le_diff_encard (h : G.ConnBetweenGE s t n) (hne : s ≠ t) (hadj : ¬ G.Adj s t) :
    n ≤ (V(G) \ {s, t}).encard := by
  simpa using h (isSepBetween_of_not_adj hne hadj)

lemma connBetweenGE_le_encard_sub_two (h : G.ConnBetweenGE s t n) (hne : s ≠ t)
    (hadj : ¬ G.Adj s t) : n ≤ V(G).encard - 2 := by
  by_cases hst : s ∈ V(G) ∧ t ∈ V(G)
  · refine (connBetweenGE_le_diff_encard h hne hadj).trans ?_
    rw [← encard_sdiff_add_encard_of_subset (Set.pair_subset hst.1 hst.2), encard_pair hne]
    exact ENat.le_sub_of_add_le_right (by simp) <| refl _
  rw [not_and_or] at hst
  obtain hs | ht := hst
  · obtain rfl := by simpa only [ne_eq, Decidable.not_not] using mt h.left_mem hs
    simp
  · obtain rfl := by simpa only [ne_eq, Decidable.not_not] using mt h.right_mem ht
    simp

lemma connBetweenGE_le_encard (h : G.ConnBetweenGE s t n) (hne : s ≠ t) (hadj : ¬ G.Adj s t) :
    n ≤ V(G).encard :=
  (connBetweenGE_le_diff_encard h hne hadj).trans <| encard_le_encard sdiff_subset

lemma connBetweenGE_add_two_le_encard (h : G.ConnBetweenGE s t n) (hs : s ∈ V(G)) (ht : t ∈ V(G))
    (hne : s ≠ t) (hadj : ¬ G.Adj s t) : n + 2 ≤ V(G).encard := by
  grw [connBetweenGE_le_encard_sub_two h hne hadj, tsub_add_cancel_of_le]
  grw [← show {s, t} ⊆ V(G) by grind, encard_pair hne]

def EdgeConnBetweenGE (G : Graph α β) (s t : α) (n : ℕ) : Prop :=
  ∀ ⦃F : Set β⦄, G.IsEdgeCutBetween F s t → n ≤ F.encard

/-- Minimum `F.encard` over edge cuts `F` between `s` and `t`, as an `ℕ∞`. -/
noncomputable def edgeConnectivityBetween (G : Graph α β) (s t : α) : ℕ∞ :=
  ⨅ F : {F : Set β // G.IsEdgeCutBetween F s t}, (F.val : Set β).encard

lemma le_edgeConnectivityBetween_iff {k : ℕ∞} (s t : α) :
    k ≤ G.edgeConnectivityBetween s t ↔
      ∀ ⦃F : Set β⦄, G.IsEdgeCutBetween F s t → k ≤ F.encard := by
  simp [edgeConnectivityBetween, le_iInf_iff, Subtype.forall]

lemma edgeConnBetweenGE_iff_le_edgeConnectivityBetween (s t : α) (n : ℕ) :
    G.EdgeConnBetweenGE s t n ↔ (n : ℕ∞) ≤ G.edgeConnectivityBetween s t := by
  simp [EdgeConnBetweenGE, le_edgeConnectivityBetween_iff]

@[simp]
lemma edgeConnBetweenGE_zero (G : Graph α β) (s t : α) : G.EdgeConnBetweenGE s t 0 := by
  simp [EdgeConnBetweenGE]

lemma EdgeConnBetweenGE.anti_right (hle : n ≤ m) (h : G.EdgeConnBetweenGE s t m) :
    G.EdgeConnBetweenGE s t n :=
  fun _ hF ↦ le_trans (ENat.natCast_le_natCast.2 hle) (h hF)

lemma edgeConnBetweenGE_one_iff : G.EdgeConnBetweenGE s t 1 ↔ G.ConnBetween s t := by
  refine ⟨fun h => ?_, fun h F hF => ?_⟩
  · by_contra hc
    simpa using h (isEdgeCutBetween_empty hc)
  obtain ⟨w, hw, rfl, rfl⟩ := h
  obtain ⟨x, hxw, hxF⟩ := hw.exists_mem_isEdgeCutBetween hF
  simp only [cast_one, one_le_encard_iff_nonempty]
  use x, hxF

@[simp]
lemma edgeConnBetweenGE_self (hs : s ∈ V(G)) (n : ℕ) : G.EdgeConnBetweenGE s s n :=
  fun _ hF => (not_isEdgeCutBetween_self hs hF).elim

lemma EdgeConnBetweenGE.of_le (h : H.EdgeConnBetweenGE s t n) (hle : H ≤ G) :
    G.EdgeConnBetweenGE s t n := by
  intro F hF
  have hF' : H.IsEdgeCutBetween (E(H) ∩ F) s t := hF.of_le hle
  have := h hF'
  exact this.trans <| encard_le_encard inter_subset_right
