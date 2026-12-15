module

public import Matroid.GraphTheory.Graph.Connected.Vertex.Defs
public import Matroid.GraphTheory.Graph.Subgraph.Delete


import all Mathlib.Combinatorics.Graph.Delete


@[expose] public section

open Set Function Nat WList

variable {α β ι : Type*} {G H K : Graph α β} {s t u v x x₁ x₂ y y₁ y₂ z : α} {n m : ℕ}
  {e e' f g : β} {C C' U V S S' T T' X Y : Set α} {F F' R R': Set β} {W P Q : WList α β}

namespace Graph

/-! ### Connectivity between two sets -/

def SetConnected (G : Graph α β) (S T : Set α) : Prop :=
  ∃ s ∈ S, ∃ t ∈ T, G.ConnBetween s t

@[simp]
lemma SetConnected_singleton (G : Graph α β) (s t : α) :
    G.SetConnected {s} {t} ↔ G.ConnBetween s t := by
  refine ⟨?_, fun h => ⟨s, rfl, t, rfl, h⟩⟩
  rintro ⟨s, rfl, t, rfl, hst⟩
  exact hst

lemma SetConnected.of_le (h : G.SetConnected S T) (hle : G ≤ H) : H.SetConnected S T := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨s, hs, t, ht, hst.mono hle⟩

lemma SetConnected.subset_left (h : G.SetConnected S T) (hS : S ⊆ S') : G.SetConnected S' T := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨s, hS hs, t, ht, hst.mono (by simp)⟩

lemma SetConnected.subset_right (h : G.SetConnected S T) (hT : T ⊆ T') : G.SetConnected S T' := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨s, hs, t, hT ht, hst.mono (by simp)⟩

lemma SetConnected.subset (h : G.SetConnected S T) (hS : S ⊆ S') (hT : T ⊆ T') :
    G.SetConnected S' T' :=
  h.subset_left hS |>.subset_right hT

lemma setConnected_refl (h : ¬ Disjoint V(G) S) : G.SetConnected S S := by
  rw [not_disjoint_iff] at h
  obtain ⟨x, hx, hxS⟩ := h
  exact ⟨x, hxS, x, hxS, by simpa⟩

@[symm]
lemma SetConnected.symm (h : G.SetConnected S T) : G.SetConnected T S := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨t, ht, s, hs, hst.symm⟩

lemma setConnected_comm : G.SetConnected S T ↔ G.SetConnected T S := by
  refine ⟨SetConnected.symm, SetConnected.symm⟩

lemma SetConnected.vertexSet_inter_left (h : G.SetConnected S T) : G.SetConnected (V(G) ∩ S) T := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨s, ⟨hst.left_mem, hs⟩, t, ht, hst.mono (by simp)⟩

lemma SetConnected.vertexSet_inter_right (h : G.SetConnected S T) :
    G.SetConnected S (V(G) ∩ T) := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact ⟨s, hs, t, ⟨hst.right_mem, ht⟩, hst.mono (by simp)⟩

lemma SetConnected.vertexSet_inter (h : G.SetConnected S T) :
    G.SetConnected (V(G) ∩ S) (V(G) ∩ T) :=
  h.vertexSet_inter_left.vertexSet_inter_right

@[simp]
lemma setConnected_left_union_iff : G.SetConnected (S ∪ S') T ↔
    G.SetConnected S T ∨ G.SetConnected S' T := by
  refine ⟨fun ⟨s, hs, t, ht, hst⟩ ↦ hs.imp (⟨s, ·, t, ht, hst⟩) (⟨s, ·, t, ht, hst⟩), ?_⟩
  rintro (⟨s, hs, t, ht, hst⟩ | ⟨s, hs, t, ht, hst⟩)
  · exact ⟨s, Or.inl hs, t, ht, hst⟩
  · exact ⟨s, Or.inr hs, t, ht, hst⟩

@[simp]
lemma setConnected_right_union_iff : G.SetConnected S (T ∪ T') ↔
    G.SetConnected S T ∨ G.SetConnected S T' := by
  refine ⟨fun ⟨s, hs, t, ht, hst⟩ ↦ ht.imp (⟨s, hs, t, ·, hst⟩) (⟨s, hs, t, ·, hst⟩), ?_⟩
  rintro (⟨s, hs, t, ht, hst⟩ | ⟨s, hs, t, ht, hst⟩)
  · exact ⟨s, hs, t, Or.inl ht, hst⟩
  · exact ⟨s, hs, t, Or.inr ht, hst⟩

lemma IsWalkFrom.SetConnected (hW : G.IsWalkFrom S T W) : G.SetConnected S T := by
  use W.first, hW.first_mem, W.last, hW.last_mem, W, hW.isWalk

lemma setConnected_iff_exists_isWalkFrom (S T : Set α) :
    G.SetConnected S T ↔ ∃ W, G.IsWalkFrom S T W := by
  refine ⟨?_, fun ⟨W, hW⟩ => ?_⟩
  · rintro ⟨_, _, _, _, w, hw, rfl, rfl⟩
    use w, hw
  · use W.first, hW.first_mem, W.last, hW.last_mem, W, hW.isWalk
alias ⟨SetConnected.exists_isWalkFrom, _⟩ := setConnected_iff_exists_isWalkFrom

lemma setConnected_iff_exists_isPathFrom (S T : Set α) :
    G.SetConnected S T ↔ ∃ P, G.IsPathFrom S T P := by
  classical
  refine ⟨?_, fun ⟨P, hP⟩ => hP.isWalkFrom.SetConnected⟩
  rintro ⟨s, hs, t, ht, h⟩
  obtain ⟨P, hP, rfl, rfl⟩ := h.exists_isPath
  exact ⟨P.betweenSets S T, hP.betweenSets_isPathFrom hs ht⟩
alias ⟨SetConnected.exists_isPathFrom, _⟩ := setConnected_iff_exists_isPathFrom

lemma ConnBetween.neighbor_setConnected (h : G.ConnBetween s t) (hne : s ≠ t)
    (hadj : ¬ G.Adj s t) : (G - ({s, t} : Set α)).SetConnected (N(G, s) \ {s}) (N(G, t) \ {t}) := by
  obtain ⟨w, hw, rfl, rfl⟩ := h.exists_isPath
  obtain ⟨x, e, w', f, y, rfl⟩ := (hw.isWalk.nontrivial_of_ne_not_adj hne hadj).exists_cons_concat
  obtain ⟨he, ⟨hw', hf, hyw'⟩, hxw', hxy⟩ := by simpa only [cons_isPath_iff, concat_first,
    concat_isPath_iff, mem_concat, not_or] using hw
  simp only [first_cons, last_cons, concat_last]
  use w'.first, ⟨⟨e, he⟩, (hxw' <| · ▸ first_mem)⟩, w'.last, ⟨⟨f, hf.symm⟩, (hyw' <| · ▸ last_mem)⟩,
    w', by simp [hw'.isWalk, hxw', hyw']

/-! ### Cut between two sets -/

@[mk_iff]
structure IsSetCut (G : Graph α β) (S T : Set α) (C : Set α) where
  subset_vertexSet : C ⊆ V(G)
  ST_disconnects : ¬ (G - C).SetConnected S T

lemma isSetCut_empty (h : ¬ G.SetConnected S T) : G.IsSetCut S T ∅ := by
  use empty_subset _
  simpa using h

lemma left_isSetCut (G : Graph α β) (S T : Set α) : G.IsSetCut S T (V(G) ∩ S) where
  subset_vertexSet := inter_subset_left
  ST_disconnects := by
    simp only [SetConnected, deleteVerts_vertexSet_inter, not_exists, not_and]
    rintro s hs t ht h
    have := by simpa only [vertexSet_deleteVerts, mem_sdiff] using h.left_mem
    exact this.2 hs

lemma right_isSetCut (G : Graph α β) (S T : Set α) : G.IsSetCut S T (V(G) ∩ T) where
  subset_vertexSet := inter_subset_left
  ST_disconnects := by
    simp only [SetConnected, deleteVerts_vertexSet_inter, not_exists, not_and]
    rintro s hs t ht h
    have := by simpa only [vertexSet_deleteVerts, mem_sdiff] using h.right_mem
    exact this.2 ht

@[symm]
lemma IsSetCut.symm (h : G.IsSetCut S T C) : G.IsSetCut T S C where
  subset_vertexSet := h.subset_vertexSet
  ST_disconnects hH := h.ST_disconnects <| hH.symm.subset_right (by simp)

lemma isSetCut_comm : G.IsSetCut S T C ↔ G.IsSetCut T S C :=
  ⟨IsSetCut.symm, IsSetCut.symm⟩

lemma IsSetCut.of_le (h : G.IsSetCut S T C) (hle : H ≤ G) : H.IsSetCut S T (V(H) ∩ C) where
  subset_vertexSet := inter_subset_left
  ST_disconnects hH := by
    rw [deleteVerts_vertexSet_inter] at hH
    exact h.ST_disconnects <| hH.of_le (deleteVerts_mono_left hle C)

lemma IsSetCut.anti_left (h : G.IsSetCut S T C) (hS : S' ⊆ S) : G.IsSetCut S' T C where
  subset_vertexSet := h.subset_vertexSet.trans (by simp)
  ST_disconnects hH := h.ST_disconnects <| hH.subset_left hS

lemma IsSetCut.anti_right (h : G.IsSetCut S T C) (hT : T' ⊆ T) : G.IsSetCut S T' C where
  subset_vertexSet := h.subset_vertexSet.trans (by simp)
  ST_disconnects hH := h.ST_disconnects <| hH.subset_right hT

lemma IsSetCut.anti (h : G.IsSetCut S T C) (hS : S' ⊆ S) (hT : T' ⊆ T) : G.IsSetCut S' T' C :=
  h.anti_left hS |>.anti_right hT

lemma IsSetCut.left_union (h₁ : G.IsSetCut S T C) (h₂ : G.IsSetCut S' T C') :
    G.IsSetCut (S ∪ S') T (C ∪ C') where
  subset_vertexSet := by simp [union_subset_iff, h₁.subset_vertexSet, h₂.subset_vertexSet]
  ST_disconnects := by
    rw [setConnected_left_union_iff]
    rintro (hST | hS'T)
    · exact h₁.ST_disconnects <| hST.of_le <| G.deleteVerts_anti_right subset_union_left
    · exact h₂.ST_disconnects <| hS'T.of_le <| G.deleteVerts_anti_right subset_union_right

lemma IsSetCut.right_union (h₁ : G.IsSetCut S T C) (h₂ : G.IsSetCut S T' C') :
    G.IsSetCut S (T ∪ T') (C ∪ C') :=
  h₁.symm.left_union h₂.symm |>.symm

lemma isSetCut_vertexSet_inter_left_iff : G.IsSetCut (V(G) ∩ S) T C ↔ G.IsSetCut S T C := by
  refine ⟨fun h => ⟨h.subset_vertexSet, fun ⟨s, hs, t, ht, hcon⟩ ↦ ?_⟩, fun h => ?_⟩
  · exact h.ST_disconnects ⟨s, ⟨hcon.left_mem.1, hs⟩, t, ht, hcon⟩
  · exact h.anti_left inter_subset_right
alias ⟨_, IsSetCut.vertexSet_inter_left⟩ := isSetCut_vertexSet_inter_left_iff

lemma isSetCut_vertexSet_inter_right_iff : G.IsSetCut S (V(G) ∩ T) C ↔ G.IsSetCut S T C := by
  refine ⟨fun h => ⟨h.subset_vertexSet, fun ⟨s, hs, t, ht, hcon⟩ ↦ ?_⟩, fun h => ?_⟩
  · exact h.ST_disconnects ⟨s, hs, t, ⟨hcon.right_mem.1, ht⟩, hcon⟩
  · exact h.anti_right inter_subset_right
alias ⟨_, IsSetCut.vertexSet_inter_right⟩ := isSetCut_vertexSet_inter_right_iff

lemma IsSetCut.of_deleteVerts (h : (G - X).IsSetCut S T C) : G.IsSetCut S T ((X ∩ V(G)) ∪ C) where
  subset_vertexSet := by
    simp only [union_subset_iff, inter_subset_right, true_and]
    exact h.subset_vertexSet.trans (by simp)
  ST_disconnects h1 := by
    refine h.ST_disconnects ?_
    convert h1 using 1
    rw [deleteVerts_deleteVerts, ← deleteVerts_vertexSet_inter, inter_comm,
      union_inter_distrib_right]
    congr
    exact inter_eq_left.mpr <| h.subset_vertexSet.trans <| by simp

@[simps (attr := grind =)]
lemma IsSetCut.of_deleteVerts' (hC : (G - X).IsSetCut S T C) :
    G.IsSetCut (S ∪ X) (T ∪ X) ((X ∩ V(G)) ∪ C) where
  subset_vertexSet := by
    simp only [union_subset_iff, inter_subset_right, true_and]
    exact hC.subset_vertexSet.trans <| (G.vertexSet_deleteVerts X) ▸ sdiff_subset
  ST_disconnects := by
    rintro ⟨s, hs, t, ht, h⟩
    have hl := h.left_mem
    have hr := h.right_mem
    simp only [vertexSet_deleteVerts, mem_sdiff, mem_union, mem_inter_iff, not_or, not_and] at hl hr
    obtain hs | hs := hs.symm
    · tauto
    obtain ht | ht := ht.symm
    · tauto
    exact hC.of_deleteVerts.ST_disconnects ⟨s, hs, t, ht, h⟩

lemma IsWalkFrom.not_disjoint_isSetCut (hW : G.IsWalkFrom S T W) (hC : G.IsSetCut S T C) :
    ¬ Disjoint V(W) C := by
  refine fun hdisj ↦ hC.ST_disconnects ⟨W.first, hW.first_mem, W.last, hW.last_mem, ?_⟩
  use W, hW.isWalk.deleteVerts hdisj

lemma IsWalkFrom.exists_mem_isSetCut (hW : G.IsWalkFrom S T W) (hC : G.IsSetCut S T C) :
    ∃ v ∈ W, v ∈ C := by
  have := hW.not_disjoint_isSetCut hC
  rwa [not_disjoint_iff] at this

lemma IsSetCut.not_disjoint_of_mem (hW : G.IsWalk W) (hu : u ∈ V(W) ∩ S) (hv : v ∈ V(W) ∩ T)
    (hC : G.IsSetCut S T C) : ¬ Disjoint V(W) C := by
  obtain ⟨w, hw, hwW⟩ := hW.of_mem_mem hu hv
  replace hwW : V(w) ⊆ V(W) := by
    obtain (h | h) := hwW
    · exact h.subset
    simpa [reverse_vertexSet] using h.subset
  have := hw.not_disjoint_isSetCut hC
  contrapose this
  exact this.mono_left hwW

lemma IsSetCut.exists_mem_of_mem (hW : G.IsWalk W) (hu : u ∈ V(W) ∩ S) (hv : v ∈ V(W) ∩ T)
    (hC : G.IsSetCut S T C) : ∃ v ∈ W, v ∈ C := by
  have := hC.not_disjoint_of_mem hW hu hv
  rwa [not_disjoint_iff] at this

lemma IsSetCut.left_trans (h₁ : G.IsSetCut S T C) (h₂ : G.IsSetCut C T U) : G.IsSetCut S T U where
  subset_vertexSet := h₂.subset_vertexSet
  ST_disconnects h := by
    obtain ⟨w, hw⟩ := h.exists_isWalkFrom
    have hwG := hw.of_le deleteVerts_le
    obtain ⟨v, hvw, hvC⟩ := hwG.exists_mem_isSetCut h₁
    classical
    have hw' : G.IsWalkFrom C T (w.suffixFromVertex v) := by
      use hwG.isWalk.suffix (w.suffixFromVertex_isSuffix v)
      · rwa [suffixFromVertex_first hvw]
      rw [suffixFromVertex_last]
      exact hwG.last_mem
    obtain ⟨u, huw', huU⟩ := hw'.exists_mem_isSetCut h₂
    exact hw.isWalk.vertexSet_subset (w.suffixFromVertex_isSuffix v |>.subset huw') |>.2 huU

lemma IsSetCut.right_trans (h₁ : G.IsSetCut S T C) (h₂ : G.IsSetCut S C U) : G.IsSetCut S T U :=
  h₁.symm.left_trans h₂.symm |>.symm

lemma IsSetCut.inter_subset (hC : G.IsSetCut S T C) : V(G) ∩ S ∩ T ⊆ C := by
  rintro x ⟨⟨hx, hxS⟩, hxT⟩
  have hw : G.IsWalkFrom S T (nil x) := ⟨by simpa, hxS, hxT⟩
  obtain ⟨v, hv, hvC⟩ := hw.exists_mem_isSetCut hC
  simp_all

lemma IsSetCut.subset_of_self (hC : G.IsSetCut S S U) : V(G) ∩ S ⊆ U := by
  simpa [inter_assoc] using hC.inter_subset

@[simp]
lemma isSetCut_self_iff (hU : U ⊆ V(G)) : G.IsSetCut S S U ↔ V(G) ∩ S ⊆ U := by
  refine ⟨fun h => h.subset_of_self, fun h => ⟨hU, ?_⟩⟩
  rintro ⟨s, hsS, t, htS, hcon⟩
  obtain ⟨hs, hsU⟩ := by simpa only [vertexSet_deleteVerts, mem_sdiff] using hcon.left_mem
  exact hsU <| h ⟨hs, hsS⟩

lemma IsSepBetween.isSetCut (hC : G.IsSepBetween s t C) :
    G.IsSetCut (insert s C) (insert t C) C where
  subset_vertexSet := hC.subset
  ST_disconnects h := by
    have hs : (V(G - C) ∩ insert s C) ⊆ {s} := by
      rintro x
      simp +contextual
    have ht : (V(G - C) ∩ insert t C) ⊆ {t} := by
      rintro x
      simp +contextual
    have := h.vertexSet_inter.subset hs ht
    rw [SetConnected_singleton] at this
    exact hC.not_connBetween this

lemma IsSetCut.left_diff (hC : G.IsSetCut S T C) : G.IsSetCut (S \ C) T C :=
  ⟨hC.subset_vertexSet.trans (by simp), fun ⟨s, hs, t, ht, hcon⟩ ↦ hC.ST_disconnects
    ⟨s, hs.1, t, ht, hcon⟩⟩

lemma IsSetCut.right_diff (hC : G.IsSetCut S T C) : G.IsSetCut S (T \ C) C :=
  ⟨hC.subset_vertexSet.trans (by simp), fun ⟨s, hs, t, ht, hcon⟩ ↦ hC.ST_disconnects
    ⟨s, hs, t, ht.1, hcon⟩⟩

lemma IsSetCut.prefixUntil_disjoint [DecidablePred (· ∈ C)] (hP : G.IsWalk P) (hPf : P.first ∈ S)
    (hPl : P.last ∈ T) (hC : G.IsSetCut S T C) : Disjoint V(P.prefixUntil (· ∈ C)) (T \ C) := by
  classical
  have hexPC : ∃ u ∈ P, u ∈ C := hC.exists_mem_of_mem hP ⟨first_mem, hPf⟩ ⟨last_mem, hPl⟩
  let PC := P.prefixUntil (· ∈ C)
  have hPC : G.IsWalkFrom S C PC := by
    use hP.prefix (P.prefixUntil_isPrefix (· ∈ C)), ?_, prefixUntil_prop_last hexPC
    simpa [PC]
  rw [disjoint_left]
  rintro x hxPC ⟨hxT, hxC⟩
  change x ∈ PC at hxPC
  let Px := PC.prefixUntilVertex x
  have hPx : G.IsWalkFrom S T Px := by
    use hPC.isWalk.prefix (PC.prefixUntilVertex_isPrefix x), ?_, prefixUntilVertex_last hxPC ▸ hxT
    simp [Px, hPC.first_mem]
  obtain ⟨v, hvPx, hvC⟩ := hPx.exists_mem_isSetCut hC
  obtain rfl := prefixUntil_last_eq_of_prop ((PC.prefixUntil_isPrefix _).mem hvPx) hvC
  rw [prefixUntil_eq_of_prefix hexPC (PC.prefixUntilVertex_isPrefix _) hvPx,
    PC.prefixUntilVertex_last hxPC] at hvC
  exact hxC hvC

lemma IsSetCut.suffixFrom_disjoint [DecidablePred (· ∈ C)] (hP : G.IsWalk P) (hPf : P.first ∈ S)
    (hPl : P.last ∈ T) (hC : G.IsSetCut S T C) : Disjoint V(P.suffixFromLast (· ∈ C)) (S \ C) := by
  unfold suffixFromLast
  rw [reverse_vertexSet]
  exact hC.symm.prefixUntil_disjoint hP.reverse (by simpa using hPl) (by simpa using hPf)

lemma IsSetCut.prefixUntil_isWalk_deleteVerts [DecidablePred (· ∈ C)] (hP : G.IsWalk P)
    (hPf : P.first ∈ S) (hPl : P.last ∈ T) (hC : G.IsSetCut S T C) :
    (G - (T \ C)).IsWalk (P.prefixUntil (· ∈ C)) := by
  rw [isWalk_deleteVerts_iff]
  use hP.prefix (P.prefixUntil_isPrefix (· ∈ C)), hC.prefixUntil_disjoint hP hPf hPl

lemma IsSetCut.suffixFrom_isWalk_deleteVerts [DecidablePred (· ∈ C)] (hP : G.IsWalk P)
    (hPf : P.first ∈ S) (hPl : P.last ∈ T) (hC : G.IsSetCut S T C) :
    (G - (S \ C)).IsWalk (P.suffixFromLast (· ∈ C)) := by
  rw [isWalk_deleteVerts_iff]
  use hP.suffix (suffixFromLast_isSuffix P (· ∈ C)), hC.suffixFrom_disjoint hP hPf hPl

section

-- proof-specific: disconnects the union cut constructed in `IsSetCut.exists_union_inter`.
private lemma not_setConnected_union_cut_left {T₁ C₁ C₂ : Set α} (h₁ : G.IsSetCut S T₁ C₁) :
    ¬ (G - ((C₁ ∩ C₂) ∪
        (C₁ ∩ {v ∈ V(G - C₂) | (G - C₂).SetConnected S {v}}) ∪
        (C₂ ∩ {v ∈ V(G - C₁) | (G - C₁).SetConnected S {v}}))).SetConnected S T₁ := by
  classical
  set U₁ := {v ∈ V(G - C₁) | (G - C₁).SetConnected S {v}}
  set U₂ := {v ∈ V(G - C₂) | (G - C₂).SetConnected S {v}}
  set Cu := (C₁ ∩ C₂) ∪ (C₁ ∩ U₂) ∪ (C₂ ∩ U₁)
  intro hconn
  obtain ⟨W, hW⟩ := hconn.exists_isPathFrom
  have hWG : G.IsPath W := hW.isPath.of_le deleteVerts_le
  have hWdj : Disjoint V(W) Cu := (isWalk_deleteVerts_iff.mp hW.isWalk).2
  have hex : ∃ v ∈ W, v ∈ C₁ :=
    (IsWalkFrom.mk hWG.isWalk hW.first_mem hW.last_mem).exists_mem_isSetCut h₁
  let P := W.prefixUntil (· ∈ C₁)
  have hPpre : P.IsPrefix W := W.prefixUntil_isPrefix (· ∈ C₁)
  have hPpath : G.IsPath P := hWG.prefix hPpre
  have hPfirst : P.first ∈ S := by rw [W.prefixUntil_first]; exact hW.first_mem
  have hPlast : P.last ∈ C₁ := W.prefixUntil_prop_last hex
  have hPdj : Disjoint V(P) Cu := hWdj.mono_left hPpre.subset
  have hPlast_not_Cu : P.last ∉ Cu := hPdj.notMem_of_mem_left last_mem
  have hPlast_not_C2 : P.last ∉ C₂ := fun h ↦ hPlast_not_Cu (Or.inl (Or.inl ⟨hPlast, h⟩))
  have hPlast_not_U2 : P.last ∉ U₂ := fun h ↦ hPlast_not_Cu (Or.inl (Or.inr ⟨hPlast, h⟩))
  have hPdjC2 : Disjoint V(P) C₂ := by
    rw [disjoint_left]
    intro u huP huC2
    obtain rfl | hne := eq_or_ne u P.last
    · exact hPlast_not_C2 huC2
    let Q := P.prefixUntilVertex u
    have hQpre : Q.IsPrefix P := P.prefixUntilVertex_isPrefix u
    have hQdjC1 : Disjoint V(Q) C₁ := by
      rw [disjoint_left]
      intro w hwQ hwC1
      have hwlast : P.last = w := prefixUntil_last_eq_of_prop (hQpre.subset hwQ) hwC1
      have hwSuf : w ∈ P.suffixFromVertex u := by
        rw [← hwlast, ← P.suffixFromVertex_last u]
        exact last_mem
      have hw_eq : u = w := hPpath.eq_of_mem_prefixUntilVertex_suffixFromVertex hwQ hwSuf huP
      exact hne (hw_eq.trans hwlast.symm)
    have hQwalk : (G - C₁).IsWalk Q := (hPpath.isWalk.prefix hQpre).deleteVerts hQdjC1
    have hQlast : Q.last = u := P.prefixUntilVertex_last huP
    have huU1 : u ∈ U₁ := by
      refine ⟨by rw [← hQlast]; exact hQwalk.vertexSet_subset last_mem,
        Q.first, by rw [P.prefixUntilVertex_first]; exact hPfirst, u, rfl, Q, hQwalk, rfl, hQlast⟩
    exact hPdj.notMem_of_mem_left huP (Or.inr ⟨huC2, huU1⟩)
  have hPwalk2 : (G - C₂).IsWalk P := hPpath.isWalk.deleteVerts hPdjC2
  exact hPlast_not_U2
    ⟨hPwalk2.vertexSet_subset last_mem, P.first, hPfirst, P.last, rfl, P, hPwalk2, rfl, rfl⟩

-- proof-specific: disconnects the intersection cut constructed in `IsSetCut.exists_union_inter`.
private lemma not_setConnected_inter_cut {T₁ T₂ C₁ C₂ : Set α}
    (h₁ : G.IsSetCut S T₁ C₁) (h₂ : G.IsSetCut S T₂ C₂) :
    ¬ (G - ((C₁ ∩ C₂) ∪
        (C₁ \ {v ∈ V(G - C₂) | (G - C₂).SetConnected S {v}}) ∪
        (C₂ \ {v ∈ V(G - C₁) | (G - C₁).SetConnected S {v}}))).SetConnected S (T₁ ∩ T₂) := by
  classical
  set Ci := (C₁ ∩ C₂) ∪
    (C₁ \ {v ∈ V(G - C₂) | (G - C₂).SetConnected S {v}}) ∪
    (C₂ \ {v ∈ V(G - C₁) | (G - C₁).SetConnected S {v}})
  intro hconn
  obtain ⟨W, hW⟩ := hconn.exists_isPathFrom
  have hWG : G.IsWalk W := hW.isWalk.of_le deleteVerts_le
  have hWdj : Disjoint V(W) Ci := (isWalk_deleteVerts_iff.mp hW.isWalk).2
  have hex : ∃ v ∈ W, v ∈ C₁ ∪ C₂ := by
    obtain ⟨v, hvW, hvC1⟩ :=
      (IsWalkFrom.mk hWG hW.first_mem hW.last_mem.1).exists_mem_isSetCut h₁
    exact ⟨v, hvW, Or.inl hvC1⟩
  let Q := W.suffixFromLast (· ∈ C₁ ∪ C₂)
  have hQsuf : Q.IsSuffix W := W.suffixFromLast_isSuffix (· ∈ C₁ ∪ C₂)
  have hQwalkG : G.IsWalk Q := hWG.suffix hQsuf
  have hQfirst : Q.first ∈ C₁ ∪ C₂ := W.suffixFromLast_prop_first hex
  have hQlast : Q.last ∈ T₁ ∩ T₂ := by rw [W.suffixFromLast_last]; exact hW.last_mem
  have hQfirst_not_Ci : Q.first ∉ Ci := hWdj.notMem_of_mem_left (hQsuf.subset first_mem)
  have hstep : ∀ {T' C C' : Set α}, G.IsSetCut S T' C' →
      Q.first ∈ C → Q.last ∈ T' →
      (∀ v ∈ Q, v ∈ C ∪ C' → Q.first = v) →
      C ∩ C' ⊆ Ci →
      C \ {v ∈ V(G - C') | (G - C').SetConnected S {v}} ⊆ Ci → False := by
    intro T' C C' hC' hQfC hQlT' hfirst hsub1 hsub2
    have hQf_not_C' : Q.first ∉ C' := fun h ↦ hQfirst_not_Ci (hsub1 ⟨hQfC, h⟩)
    have hQf_U' : Q.first ∈ {v ∈ V(G - C') | (G - C').SetConnected S {v}} := by
      by_contra hnot
      exact hQfirst_not_Ci (hsub2 ⟨hQfC, hnot⟩)
    have hQdjC' : Disjoint V(Q) C' := by
      rw [disjoint_left]
      intro v hvQ hvC'
      have hveq : Q.first = v := hfirst v hvQ (Or.inr hvC')
      exact hQf_not_C' (by rw [hveq]; exact hvC')
    have hQwalk' : (G - C').IsWalk Q := hQwalkG.deleteVerts hQdjC'
    obtain ⟨s, hs, -, rfl, hsQ⟩ := hQf_U'.2
    exact hC'.ST_disconnects ⟨s, hs, Q.last, hQlT', hsQ.trans ⟨Q, hQwalk', rfl, rfl⟩⟩
  obtain hQf1 | hQf2 := hQfirst
  · exact hstep h₂ hQf1 hQlast.2 (fun _ hvQ hv ↦ suffixFromLast_first_eq_of_prop hvQ hv)
      (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
  · exact hstep h₁ hQf2 hQlast.1
      (fun _ hvQ hv ↦ suffixFromLast_first_eq_of_prop hvQ hv.symm)
      (by rw [inter_comm]; exact subset_union_left.trans subset_union_left) subset_union_right

/-- Submodularity of vertex set cuts: given an `S`-`T₁` cut `C₁` and an `S`-`T₂` cut `C₂`,
there exist an `S`-`(T₁ ∪ T₂)` cut `Cu` and an `S`-`(T₁ ∩ T₂)` cut `Ci` with
`Cu ∪ Ci = C₁ ∪ C₂` and `Cu ∩ Ci = C₁ ∩ C₂`. -/
lemma IsSetCut.exists_union_inter {T₁ T₂ C₁ C₂ : Set α}
    (h₁ : G.IsSetCut S T₁ C₁) (h₂ : G.IsSetCut S T₂ C₂) :
    ∃ Cu Ci, G.IsSetCut S (T₁ ∪ T₂) Cu ∧ G.IsSetCut S (T₁ ∩ T₂) Ci ∧
      Cu ∪ Ci = C₁ ∪ C₂ ∧ Cu ∩ Ci = C₁ ∩ C₂ := by
  let U₁ := {v ∈ V(G - C₁) | (G - C₁).SetConnected S {v}}
  let U₂ := {v ∈ V(G - C₂) | (G - C₂).SetConnected S {v}}
  let Cu := (C₁ ∩ C₂) ∪ (C₁ ∩ U₂) ∪ (C₂ ∩ U₁)
  let Ci := (C₁ ∩ C₂) ∪ (C₁ \ U₂) ∪ (C₂ \ U₁)
  have hCu_sub : Cu ⊆ V(G) :=
    union_subset (union_subset (inter_subset_left.trans h₁.subset_vertexSet)
      (inter_subset_left.trans h₁.subset_vertexSet)) (inter_subset_left.trans h₂.subset_vertexSet)
  have hCi_sub : Ci ⊆ V(G) :=
    union_subset (union_subset (inter_subset_left.trans h₁.subset_vertexSet)
      (sdiff_subset.trans h₁.subset_vertexSet)) (sdiff_subset.trans h₂.subset_vertexSet)
  have hCu_symm : Cu = (C₂ ∩ C₁) ∪ (C₂ ∩ U₁) ∪ (C₁ ∩ U₂) := by
    ext v; simp only [Cu, mem_union, mem_inter_iff]; tauto
  refine ⟨Cu, Ci, ⟨hCu_sub, ?_⟩, ⟨hCi_sub, not_setConnected_inter_cut h₁ h₂⟩, ?_, ?_⟩
  · rw [setConnected_right_union_iff, not_or]
    exact ⟨not_setConnected_union_cut_left h₁, by
      rw [hCu_symm]; exact not_setConnected_union_cut_left h₂⟩
  · ext v; simp only [Cu, Ci, mem_union, mem_inter_iff, mem_sdiff]; tauto
  · ext v; simp only [Cu, Ci, mem_union, mem_inter_iff, mem_sdiff]; tauto

end

structure IsEdgeSetCut (G : Graph α β) (S T : Set α) (C : Set β) where
  subset_edgeSet : C ⊆ E(G)
  ST_disconnects : ¬ (G ＼ C).SetConnected S T

lemma isEdgeSetCut_empty (h : ¬ G.SetConnected S T) : G.IsEdgeSetCut S T ∅ where
  subset_edgeSet := empty_subset _
  ST_disconnects := by simpa using h

lemma IsWalkFrom.not_disjoint_isEdgeSetCut (hW : G.IsWalkFrom S T W) (hC : G.IsEdgeSetCut S T F) :
    ¬ Disjoint E(W) F := by
  intro hdisj
  apply hC.ST_disconnects ⟨W.first, hW.first_mem, W.last, hW.last_mem, ?_⟩
  use W, hW.isWalk.deleteEdges hdisj

lemma IsWalkFrom.exists_mem_isEdgeSetCut (hW : G.IsWalkFrom S T W) (hC : G.IsEdgeSetCut S T F) :
    ∃ e ∈ E(W), e ∈ F := by
  have := hW.not_disjoint_isEdgeSetCut hC
  rwa [not_disjoint_iff] at this

lemma IsEdgeSetCut.disjoint (hF : G.IsEdgeSetCut S T F) : Disjoint V(G) (S ∩ T) := by
  by_contra h
  rw [not_disjoint_iff] at h
  obtain ⟨x, hx, hxS, hxT⟩ := h
  exact hF.ST_disconnects ⟨x, hxS, x, hxT, by simpa⟩

lemma not_isEdgeSetCut_of_not_disjoint (hdj : ¬ Disjoint V(G) (S ∩ T)) : ¬ G.IsEdgeSetCut S T F :=
  mt IsEdgeSetCut.disjoint hdj

noncomputable def inc_vert (e : E(G)) : α :=
  exists_isLink_of_mem_edgeSet e.prop |>.choose

@[simp]
lemma inc_vert_inc (e : E(G)) : G.Inc e (inc_vert e) :=
  exists_isLink_of_mem_edgeSet e.prop |>.choose_spec

lemma inc_vert_mem (e : E(G)) : inc_vert e ∈ V(G) :=
  inc_vert_inc e |>.vertex_mem

open Notation in
private lemma inc_vert_foo : ∀ e ∈ E(G) ∩ F, ∃ x ∈ inc_vert '' (E(G) ↓∩ F), G.Inc e x := by
  rintro e ⟨he, heF⟩
  use inc_vert ⟨e, he⟩
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_left, inc_vert_inc ⟨e, he⟩,
    and_true]
  use e, heF, he

open Notation in
theorem IsEdgeSetCut.isSetCut (hF : G.IsEdgeSetCut S T F) :
    G.IsSetCut S T (inc_vert '' (E(G) ↓∩ F)) where
  subset_vertexSet := by
    rintro x ⟨e, he, rfl⟩
    exact inc_vert_mem e
  ST_disconnects h := hF.ST_disconnects <| h.of_le <| G.deleteVerts_le_deleteEdges inc_vert_foo

/-! ### Ensemble of paths between two sets -/

structure SetEnsemble (G : Graph α β) where
  paths : Set (WList α β)
  disjoint : paths.Pairwise (Disjoint on WList.vertexSet)
  valid : ∀ ⦃P⦄, P ∈ paths → G.IsPath P

namespace SetEnsemble
variable {A : G.SetEnsemble}

def between (A : G.SetEnsemble) (S T : Set α) :=
    ∀ ⦃P⦄, P ∈ A.paths → G.IsPathFrom S T P

def vertexPartition (A : G.SetEnsemble) : Partition (Set α) :=
  Partition.ofPairwiseDisjoint' (parts := WList.vertexSet '' A.paths) (by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hPQ
    refine A.disjoint hP hQ (hPQ <| · ▸ rfl)) (by
    rintro _ ⟨P, hP, rfl⟩
    rw [bot_eq_empty, Set.ne_empty_iff_nonempty]
    exact ⟨P.first, P.first_mem⟩)

@[simp]
lemma vertexSet_mem_vertexPartition (A : G.SetEnsemble) (hP : P ∈ A.paths) :
    V(P) ∈ A.vertexPartition := by
  use P

def vertexSet (A : G.SetEnsemble) : Set α :=
  A.vertexPartition.supp

@[simp]
lemma mem_vertexSet_iff (A : G.SetEnsemble) :
    v ∈ A.vertexSet ↔ ∃ P ∈ A.paths, v ∈ P := by
  refine ⟨fun ⟨V, hV, hv⟩ ↦ ?_, fun ⟨P, hP, hvP⟩ ↦ ⟨V(P), (by use P), hvP⟩⟩
  obtain ⟨P, hP, rfl⟩ := by simpa [vertexPartition] using hV
  use P, hP, hv

@[simp]
lemma subset_vertexSet_of_mem (hP : P ∈ A.paths) :
    V(P) ⊆ A.vertexSet :=
  fun _ hvP ↦ A.mem_vertexSet_iff.mpr ⟨P, hP, hvP⟩

lemma vertexSet_subset (A : G.SetEnsemble) : A.vertexSet ⊆ V(G) := by
  rintro v
  simp only [mem_vertexSet_iff, forall_exists_index, and_imp]
  exact fun _ hP hvP ↦ (A.valid hP).vertexSet_subset hvP

lemma vertexSet_eq_biUnion (A : G.SetEnsemble) : A.vertexSet = ⋃ P ∈ A.paths, V(P) := by
  ext v
  simp

lemma image_first_subset (A : G.SetEnsemble) : first '' A.paths ⊆ A.vertexSet := by
  rintro _ ⟨P, hP, rfl⟩
  simp only [mem_vertexSet_iff]
  use P, hP, first_mem

lemma image_last_subset (A : G.SetEnsemble) : last '' A.paths ⊆ A.vertexSet := by
  rintro _ ⟨P, hP, rfl⟩
  simp only [mem_vertexSet_iff]
  use P, hP, last_mem

@[simps (attr := grind =)]
def empty (G : Graph α β) : G.SetEnsemble where
  paths := ∅
  disjoint := by simp
  valid := by simp

@[simp]
lemma empty_between (S T : Set α) : (empty G).between S T := by
  simp [between]

@[simp]
def single (hP : G.IsPath P) : G.SetEnsemble where
  paths := {P}
  disjoint := by simp
  valid := by simp [hP]

@[simp]
lemma single_between (hP : G.IsPathFrom S T P) : (single hP.isPath).between S T := by
  simpa [between]

noncomputable def of_vertex (A : G.SetEnsemble) (v : α) (hv : v ∈ A.vertexSet) : WList α β :=
  (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.1.1.choose

@[simp]
lemma of_vertex_mem_setEnsemble (hv : v ∈ A.vertexSet) : A.of_vertex v hv ∈ A.paths :=
  (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.1.1.choose_spec.1

@[simp]
lemma mem_of_vertex (hv : v ∈ A.vertexSet) : v ∈ A.of_vertex v hv := by
  have := (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.1.1.choose_spec.2
  have := this ▸ (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.1.2
  rwa [← WList.mem_vertexSet_iff]

lemma eq_of_vertex_mem (hv : v ∈ A.vertexSet) (hP : P ∈ A.paths) (hvP : v ∈ P) :
    P = A.of_vertex v hv := by
  refine A.disjoint.eq hP (A.of_vertex_mem_setEnsemble hv) ?_
  rw [not_disjoint_iff]
  use P.first, P.first_mem
  let S := (A.vertexPartition.exists_unique_of_mem_supp hv).choose
  have : V(A.of_vertex v hv) = S :=
    (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.1.1.choose_spec.2
  have hS : V(P) = S := (A.vertexPartition.exists_unique_of_mem_supp hv).choose_spec.2 V(P)
    (by simp [hvP, hP])
  rw [this, ← hS]
  exact P.first_mem

lemma of_vertex_injOn_first (hu : u ∈ first '' A.paths) (hv : v ∈ first '' A.paths) :
    A.of_vertex u (A.image_first_subset hu) = A.of_vertex v (image_first_subset A hv) ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨P, hP, rfl⟩ := by exact hu
  obtain ⟨Q, hQ, rfl⟩ := by exact hv
  rw [← A.eq_of_vertex_mem (A.image_first_subset hu) hP first_mem,
    ← A.eq_of_vertex_mem (image_first_subset A hv) hQ first_mem] at h
  exact h ▸ rfl

lemma of_vertex_injOn_last (hu : u ∈ last '' A.paths) (hv : v ∈ last '' A.paths) :
    A.of_vertex u (A.image_last_subset hu) = A.of_vertex v (image_last_subset A hv) ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨P, hP, rfl⟩ := by exact hu
  obtain ⟨Q, hQ, rfl⟩ := by exact hv
  rw [← A.eq_of_vertex_mem (A.image_last_subset hu) hP last_mem,
    ← A.eq_of_vertex_mem (image_last_subset A hv) hQ last_mem] at h
  exact h ▸ rfl

lemma between.image_last_eq_inter (hAST : A.between S T) : last '' A.paths = T ∩ A.vertexSet := by
  ext x
  simp only [mem_image, mem_inter_iff, mem_vertexSet_iff]
  refine ⟨fun ⟨P, hPA, hx⟩ => ?_, fun ⟨hxT, P, hPA, hxP⟩ => by use P, hPA,
    (hAST hPA |>.eq_last_of_mem hxP hxT).symm⟩
  subst x
  use hAST hPA |>.last_mem, P, hPA, last_mem

lemma between.image_first_eq_inter (hAST : A.between S T) : first '' A.paths = S ∩ A.vertexSet := by
  ext x
  simp only [mem_image, mem_inter_iff, mem_vertexSet_iff]
  refine ⟨fun ⟨P, hPA, hx⟩ => ?_, fun ⟨hxS, P, hPA, hxP⟩ => by use P, hPA,
    (hAST hPA |>.eq_first_of_mem hxP hxS).symm⟩
  subst x
  use hAST hPA |>.first_mem, P, hPA, first_mem

end SetEnsemble

/-! ### k-connectivity between two sets -/

/-- Minimum `C.encard` over vertex set cuts `C` between `S` and `T`, as an `ℕ∞`. -/
noncomputable def setConnectivity (G : Graph α β) (S T : Set α) : ℕ∞ :=
  ⨅ C : {C : Set α // G.IsSetCut S T C}, (C.val : Set α).encard

lemma le_setConnectivity_iff {k : ℕ∞} (S T : Set α) :
    k ≤ G.setConnectivity S T ↔ ∀ ⦃C : Set α⦄, G.IsSetCut S T C → k ≤ C.encard := by
  simp [setConnectivity, le_iInf_iff, Subtype.forall]

lemma setConnectivity_comm : G.setConnectivity S T = G.setConnectivity T S := by
  refine le_antisymm ?_ ?_ <;>
  · rw [le_setConnectivity_iff]
    exact fun _ hC ↦ (le_setConnectivity_iff _ _).1 le_rfl hC.symm

@[simp]
lemma setConnectivity_vertexSet_inter_left :
    G.setConnectivity (V(G) ∩ S) T = G.setConnectivity S T := by
  refine le_antisymm ?_ ?_ <;> rw [le_setConnectivity_iff]
  · exact fun _ hC ↦ le_setConnectivity_iff .. |>.1 le_rfl <|
      isSetCut_vertexSet_inter_left_iff.mpr hC
  exact fun _ hC ↦ le_setConnectivity_iff .. |>.1 le_rfl <|
    isSetCut_vertexSet_inter_left_iff.mp hC

@[simp]
lemma setConnectivity_vertexSet_inter_right :
    G.setConnectivity S (V(G) ∩ T) = G.setConnectivity S T := by
  refine le_antisymm ?_ ?_ <;> rw [le_setConnectivity_iff]
  · exact fun _ hC ↦ le_setConnectivity_iff .. |>.1 le_rfl <|
      isSetCut_vertexSet_inter_right_iff.mpr hC
  exact fun _ hC ↦ le_setConnectivity_iff .. |>.1 le_rfl <|
    isSetCut_vertexSet_inter_right_iff.mp hC

@[simp]
lemma one_le_setConnectivity_iff : 1 ≤ G.setConnectivity S T ↔ G.SetConnected S T := by
  simp_rw [le_setConnectivity_iff, one_le_encard_iff_nonempty]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    simpa using h <| isSetCut_empty hc
  rintro ⟨s, hs, t, ht, w, hw, rfl, rfl⟩ C hC
  obtain ⟨x, hxw, hxC⟩ := (show G.IsWalkFrom S T w from ⟨hw, hs, ht⟩).exists_mem_isSetCut hC
  use x, hxC

lemma setConnectivity_le_deleteVert_add_encard (G : Graph α β) (S T : Set α) (X : Set α) :
    G.setConnectivity S T ≤ (G - X).setConnectivity (S \ X) (T \ X) + (X ∩ V(G)).encard := by
  rw [← tsub_le_iff_right, le_setConnectivity_iff]
  intro C hC
  rw [tsub_le_iff_right, add_comm]
  exact ((le_setConnectivity_iff S T).1 le_rfl <|
    hC.of_deleteVerts'.anti (by simp) (by simp)).trans (encard_union_le _ _)

@[gcongr]
lemma setConnectivity_left_mono (hS : S ⊆ S') : G.setConnectivity S T ≤ G.setConnectivity S' T := by
  rw [le_setConnectivity_iff]
  exact fun _ hC ↦ (le_setConnectivity_iff S T).1 le_rfl (hC.anti_left hS)

@[gcongr]
lemma setConnectivity_right_mono (hT : T ⊆ T') :
    G.setConnectivity S T ≤ G.setConnectivity S T' := by
  rw [setConnectivity_comm, setConnectivity_comm (T := T')]
  exact setConnectivity_left_mono hT

@[gcongr]
lemma setConnectivity_mono (h : G ≤ H) (S T) : G.setConnectivity S T ≤ H.setConnectivity S T := by
  rw [le_setConnectivity_iff]
  exact fun _ hC ↦ ((le_setConnectivity_iff S T).1 le_rfl (hC.of_le h)).trans
    (encard_le_encard inter_subset_right)

lemma inter_encard_le_setConnectivity (G : Graph α β) (S T) :
    (V(G) ∩ S ∩ T).encard ≤ G.setConnectivity S T :=
  (le_setConnectivity_iff _ _).2 fun _ hC ↦ encard_le_encard hC.inter_subset

lemma setConnectivity_le_inter_left_encard (G : Graph α β) (S T) :
    G.setConnectivity S T ≤ (V(G) ∩ S).encard :=
  (le_setConnectivity_iff S T).1 le_rfl (left_isSetCut G S T)

lemma setConnectivity_le_inter_right_encard (G : Graph α β) (S T) :
    G.setConnectivity S T ≤ (V(G) ∩ T).encard :=
  (le_setConnectivity_iff S T).1 le_rfl (right_isSetCut G S T)

lemma setConnectivity_self : G.setConnectivity S S = (V(G) ∩ S).encard :=
  (setConnectivity_le_inter_left_encard (T := S) ..).antisymm <| by
    simpa [inter_assoc, inter_self] using G.inter_encard_le_setConnectivity S S

/-- Submodularity of vertex set connectivity in the second argument. -/
lemma setConnectivity_union_add_inter_le (G : Graph α β) (S T₁ T₂ : Set α) :
    G.setConnectivity S (T₁ ∪ T₂) + G.setConnectivity S (T₁ ∩ T₂) ≤
      G.setConnectivity S T₁ + G.setConnectivity S T₂ := by
  refine ENat.le_iInf_add_iInf fun C₁ C₂ ↦ ?_
  obtain ⟨Cu, Ci, hCu, hCi, hunion, hinter⟩ := C₁.2.exists_union_inter C₂.2
  calc
    G.setConnectivity S (T₁ ∪ T₂) + G.setConnectivity S (T₁ ∩ T₂)
      ≤ Cu.encard + Ci.encard :=
        add_le_add ((le_setConnectivity_iff S (T₁ ∪ T₂)).1 le_rfl hCu)
          ((le_setConnectivity_iff S (T₁ ∩ T₂)).1 le_rfl hCi)
    _ = C₁.1.encard + C₂.1.encard := by
        rw [← encard_union_add_encard_inter, hunion, hinter, encard_union_add_encard_inter]


def SetConnGE (G : Graph α β) (S T : Set α) (n : ℕ) : Prop :=
  ∀ ⦃C : Set α⦄, G.IsSetCut S T C → n ≤ C.encard

lemma setConnGE_iff_le_setConnectivity (S T : Set α) (n : ℕ) :
    G.SetConnGE S T n ↔ (n : ℕ∞) ≤ G.setConnectivity S T := by
  simp [SetConnGE, le_setConnectivity_iff]

@[simp]
lemma SetConnGE_zero (G : Graph α β) (S T : Set α) : G.SetConnGE S T 0 := by
  simp [SetConnGE]

lemma SetConnGE.anti_right (hle : n ≤ m) (h : G.SetConnGE S T m) : G.SetConnGE S T n :=
  fun _ hC ↦ le_trans (by simpa) (h hC)

@[symm]
lemma SetConnGE.symm (h : G.SetConnGE S T n) : G.SetConnGE T S n :=
  fun _ hC => h hC.symm

lemma setConnGE_comm : G.SetConnGE S T n ↔ G.SetConnGE T S n :=
  ⟨SetConnGE.symm, SetConnGE.symm⟩

lemma setConnGE_vertexSet_inter_left_iff : G.SetConnGE (V(G) ∩ S) T n ↔ G.SetConnGE S T n := by
  refine ⟨fun h C hC => ?_, fun h C hC => ?_⟩
  · rw [← isSetCut_vertexSet_inter_left_iff] at hC
    exact h hC
  · rw [isSetCut_vertexSet_inter_left_iff] at hC
    exact h hC
alias ⟨_, SetConnGE.vertexSet_inter_left⟩ := setConnGE_vertexSet_inter_left_iff

lemma setConnGE_vertexSet_inter_right_iff : G.SetConnGE S (V(G) ∩ T) n ↔ G.SetConnGE S T n := by
  refine ⟨fun h C hC => ?_, fun h C hC => ?_⟩
  · rw [← isSetCut_vertexSet_inter_right_iff] at hC
    exact h hC
  · rw [isSetCut_vertexSet_inter_right_iff] at hC
    exact h hC
alias ⟨_, SetConnGE.vertexSet_inter_right⟩ := setConnGE_vertexSet_inter_right_iff

@[simp]
lemma setConnGE_one_iff : G.SetConnGE S T 1 ↔ G.SetConnected S T := by
  refine ⟨fun h => ?_, fun h C hC => ?_⟩
  · by_contra hc
    simpa using h <| isSetCut_empty hc
  obtain ⟨s, hs, t, ht, w, hw, rfl, rfl⟩ := h
  have hwF : G.IsWalkFrom S T w := ⟨hw, hs, ht⟩
  obtain ⟨x, hxw, hxC⟩ := hwF.exists_mem_isSetCut hC
  simp only [cast_one, one_le_encard_iff_nonempty]
  use x, hxC

lemma SetConnGE.SetConnected (h : G.SetConnGE S T n) (hn : n ≠ 0) : G.SetConnected S T := by
  unfold SetConnGE at h
  contrapose! h
  use ∅, isSetCut_empty h
  change (∅ : Set α).encard < n
  rw [encard_empty]
  simpa using pos_of_ne_zero hn

lemma SetConnGE.exists_isPathFrom (h : G.SetConnGE S T n) (hn : n ≠ 0) :
    ∃ P, G.IsPathFrom S T P := by
  classical
  obtain ⟨s, hs, t, ht, hst⟩ := h.SetConnected hn
  obtain ⟨P, hP, rfl, rfl⟩ := hst.exists_isPath
  exact ⟨P.betweenSets S T, hP.betweenSets_isPathFrom hs ht⟩

lemma SetConnGE.deleteVerts (h : G.SetConnGE S T n) (X : Set α) :
    (G - X).SetConnGE S T (n - (X ∩ V(G)).encard).toNat := by
  intro C hC
  have := by simpa only using h (hC.of_deleteVerts)
  exact (ENat.natCast_toNat_le_self _).trans <| tsub_le_iff_left.mpr <| this.trans
    <| encard_union_le ..

lemma SetConnGE.deleteVerts' (h : G.SetConnGE S T n) (X : Set α) :
    (G - X).SetConnGE (S \ X) (T \ X) (n - (X ∩ V(G)).encard).toNat := by
  intro C hC
  have := by simpa only using h ((hC.of_deleteVerts').anti (by simp) (by simp))
  exact (ENat.natCast_toNat_le_self _).trans <| tsub_le_iff_left.mpr <| this.trans
    <| encard_union_le ..

lemma SetConnGE.subset (h : G.SetConnGE S T n) (hS : S ⊆ S') (hT : T ⊆ T') : G.SetConnGE S' T' n :=
  fun _ hC ↦ h (hC.anti hS hT)

lemma setConnGE_inter_ncard (hFin : (V(G) ∩ S ∩ T).Finite) :
    G.SetConnGE S T (V(G) ∩ S ∩ T).ncard := by
  intro C hC
  rw [Set.ncard_def, ENat.natCast_toNat (by simpa)]
  exact encard_le_encard (hC.inter_subset)

lemma SetConnGE.left_encard_le (h : G.SetConnGE S T n) : n ≤ (V(G) ∩ S).encard :=
  h (left_isSetCut G S T)

lemma SetConnGE.right_encard_le (h : G.SetConnGE S T n) : n ≤ (V(G) ∩ T).encard :=
  h (right_isSetCut G S T)

lemma SetConnGE.subset_of_left_bound (h : G.SetConnGE S T S.ncard) (hS : S.Finite) : S ⊆ V(G) := by
  simpa using (hS.inter_of_right _).eq_of_subset_of_encard_le inter_subset_right
  <| hS.cast_ncard_eq ▸ h.left_encard_le

lemma SetConnGE.subset_of_right_bound (h : G.SetConnGE S T T.ncard) (hT : T.Finite) : T ⊆ V(G) := by
  simpa using (hT.inter_of_right _).eq_of_subset_of_encard_le inter_subset_right
  <| hT.cast_ncard_eq ▸ h.right_encard_le

lemma SetConnGE.left_bound_anti (hS : S.Finite) (h : G.SetConnGE S T S.ncard) (hU : U ⊆ S) :
    G.SetConnGE U T U.ncard := by
  intro C hC
  obtain htop | hCFin := eq_or_ne C.encard ⊤
  · simp [htop]
  rw [encard_ne_top_iff] at hCFin
  have hSG := h.subset_of_left_bound hS
  have := G.left_isSetCut (S \ U) T |>.left_union hC
  rw [sdiff_union_self, union_eq_left.mpr hU, inter_eq_right.mpr (sdiff_subset.trans hSG)] at this
  replace h := h this |>.trans <| encard_union_le (S \ U) C
  rw [add_comm, encard_sdiff hU (hS.subset hU)] at h
  rw [← hCFin.cast_ncard_eq, ← hS.cast_ncard_eq, ← (hS.subset hU).cast_ncard_eq] at *
  norm_cast at h ⊢
  have := ncard_le_ncard hU hS
  lia

lemma SetConnGE.right_bound_anti (hT : T.Finite) (h : G.SetConnGE S T T.ncard) (hU : U ⊆ T) :
    G.SetConnGE S U U.ncard :=
  h.symm.left_bound_anti hT hU |>.symm

lemma setConnGE_self (hS : S.Finite) (hsu : S ⊆ V(G)) : G.SetConnGE S S S.ncard := by
  intro C hC
  rw [hS.cast_ncard_eq]
  have := hC.subset_of_self
  rw [inter_eq_right.mpr hsu] at this
  exact encard_le_encard this

def EdgeSetConnGE (G : Graph α β) (S T : Set α) (n : ℕ) : Prop :=
  ∀ ⦃F : Set β⦄, G.IsEdgeSetCut S T F → n ≤ F.encard

/-- Minimum `F.encard` over edge set cuts `F` between `S` and `T`, as an `ℕ∞`. -/
noncomputable def edgeSetConnectivity (G : Graph α β) (S T : Set α) : ℕ∞ :=
  ⨅ F : {F : Set β // G.IsEdgeSetCut S T F}, (F.val : Set β).encard

lemma le_edgeSetConnectivity_iff {k : ℕ∞} (S T : Set α) :
    k ≤ G.edgeSetConnectivity S T ↔ ∀ ⦃F : Set β⦄, G.IsEdgeSetCut S T F → k ≤ F.encard := by
  simp [edgeSetConnectivity, le_iInf_iff, Subtype.forall]

lemma edgeSetConnGE_iff_le_edgeSetConnectivity (S T : Set α) (n : ℕ) :
    G.EdgeSetConnGE S T n ↔ (n : ℕ∞) ≤ G.edgeSetConnectivity S T := by
  simp [EdgeSetConnGE, le_edgeSetConnectivity_iff]

@[simp]
lemma EdgeSetConnGE_zero (G : Graph α β) (S T : Set α) : G.EdgeSetConnGE S T 0 := by
  simp [EdgeSetConnGE]

lemma EdgeSetConnGE.anti_right (hle : n ≤ m) (h : G.EdgeSetConnGE S T m) :
    G.EdgeSetConnGE S T n :=
  fun _ hF ↦ le_trans (by simpa) (h hF)

@[simp]
lemma EdgeSetConnGE_one_iff : G.EdgeSetConnGE S T 1 ↔ G.SetConnected S T := by
  refine ⟨fun h => ?_, fun h F hF => ?_⟩
  · by_contra hc
    simpa using h <| isEdgeSetCut_empty hc
  obtain ⟨s, hs, t, ht, w, hw, rfl, rfl⟩ := h
  have hwF : G.IsWalkFrom S T w := ⟨hw, hs, ht⟩
  obtain ⟨x, hxw, hxF⟩ := hwF.exists_mem_isEdgeSetCut hF
  simp only [cast_one, one_le_encard_iff_nonempty]
  use x, hxF

lemma EdgeSetConnGE.of_not_disjoint (hdj : ¬ Disjoint V(G) (S ∩ T)) : G.EdgeSetConnGE S T n :=
  fun _ hF ↦ (hdj hF.disjoint).elim

-- lemma SetConnGE.edgeSetConnGE (h : G.SetConnGE S T n) : G.EdgeSetConnGE S T n :=
--   fun _ hF ↦ h hF.isSetCut |>.trans (encard_image_le _ _)
--   |>.trans (encard_preimage_val_le_encard_right _ _)
