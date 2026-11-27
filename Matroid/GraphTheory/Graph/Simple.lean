module

public import Matroid.ForMathlib.Partition.Rep
public import Matroid.GraphTheory.Graph.Map

import Matroid.GraphTheory.Graph.Subgraph.Delete
import Matroid.GraphTheory.Graph.Subgraph.Union
import Mathlib.Tactic.Basify


@[expose] public section

variable {α β : Type*} {x y z u v w a b : α} {e f : β} {G H : Graph α β} {F F₁ F₂ : Set β}
    {X Y : Set α} {G H : Graph α β} {P : WList α β}

open Set Function WList

namespace Graph

/-- A loopless graph is one where the ends of every edge are distinct. -/
@[mk_iff]
protected class Loopless (G : Graph α β) : Prop where
  not_isLoopAt : ∀ e x, ¬ G.IsLoopAt e x

@[simp]
lemma not_isLoopAt (G : Graph α β) [G.Loopless] (e : β) (x : α) : ¬ G.IsLoopAt e x :=
  Loopless.not_isLoopAt e x

lemma not_adj_self (G : Graph α β) [G.Loopless] (x : α) : ¬ G.Adj x x :=
  fun ⟨e, he⟩ ↦ Loopless.not_isLoopAt e x he

lemma Adj.ne [G.Loopless] (hxy : G.Adj x y) : x ≠ y :=
  fun h ↦ G.not_adj_self x <| h ▸ hxy

lemma IsLink.ne [G.Loopless] (he : G.IsLink e x y) : x ≠ y :=
  Adj.ne ⟨e, he⟩

lemma loopless_iff_forall_ne_of_adj : G.Loopless ↔ ∀ x y, G.Adj x y → x ≠ y :=
  ⟨fun _ _ _ h ↦ h.ne, fun h ↦ ⟨fun _ x hex ↦ h x x hex.adj rfl⟩⟩

lemma vertexSet_nontrivial_of_edgeSet_nonempty [G.Loopless] (hE : E(G).Nonempty) :
    V(G).Nontrivial := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  exact ⟨x, hxy.left_mem, y, hxy.right_mem, hxy.adj.ne⟩

lemma Loopless.mono (hG : G.Loopless) (hle : H ≤ G) : H.Loopless := by
  rw [loopless_iff_forall_ne_of_adj] at hG ⊢
  exact fun x y hxy ↦ hG x y <| hxy.of_le hle

@[simp]
lemma Inc.isNonloopAt [G.Loopless] (h : G.Inc e x) : G.IsNonloopAt e x :=
  h.isLoopAt_or_isNonloopAt.elim (False.elim ∘ Loopless.not_isLoopAt _ _) id

@[simp]
lemma setOf_isLoopAt_empty [G.Loopless] : {e | G.IsLoopAt e x} = ∅ := by
  ext e
  simp

lemma setOf_isNonloopAt_incEdges [G.Loopless] (x : α) : {e | G.IsNonloopAt e x} = E(G, x) := by
  ext e
  simp +contextual [iff_def, IsNonloopAt.inc]

@[simp]
lemma setLinkEdges_singleton_compl_eq_incEdges (G : Graph α β) [G.Loopless] (x : α) :
    E(G, {x}, V(G) \ {x}) = E(G, x) := by
  rw [setLinkEdges_singleton_eq_setOf_isNonloopAt, setOf_isNonloopAt_incEdges]

@[simp]
instance noEdge_loopless {X : Set α} {β : Type*} : (noEdge X β).Loopless := by
  simp [loopless_iff]

@[simp]
lemma IsComplete.neighbors [G.Loopless] (h : G.IsComplete) (hx : x ∈ V(G)) :
    N(G, x) = V(G) \ {x} := by
  ext y
  simp only [Neighbor, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
  exact ⟨fun hadj ↦ ⟨hadj.right_mem, hadj.ne.symm⟩, fun ⟨hy, hne⟩ ↦ h x hx y hy (Ne.symm hne)⟩

instance [G.Loopless] (X : Set α) : G[X].Loopless where
  not_isLoopAt e x (h : G[X].IsLink e x x) := h.1.adj.ne rfl

instance [G.Loopless] (X : Set α) : (G - X).Loopless :=
  ‹G.Loopless›.mono deleteVerts_le

instance [G.Loopless] (F : Set β) : (G ↾ F).Loopless :=
  ‹G.Loopless›.mono restrict_le

instance [G.Loopless] (F : Set β) : (G ＼ F).Loopless :=
  ‹G.Loopless›.mono deleteEdges_le

lemma eq_noEdge_or_vertexSet_nontrivial (G : Graph α β) [G.Loopless] :
    (G = ⊥) ∨ (∃ x, G = Graph.noEdge {x} β) ∨ V(G).Nontrivial := by
  obtain rfl | ⟨v, hv⟩ := G.eq_bot_or_vertexSet_nonempty
  · simp
  obtain h | h := eq_singleton_or_nontrivial hv
  · refine .inr <| .inl ⟨v, Graph.ext (by simpa) fun e x y ↦ ?_⟩
    simp only [noEdge_isLink, iff_false]
    refine fun he ↦ he.adj.ne ?_
    rw [show x = v by simpa [h] using he.left_mem, show y = v by simpa [h] using he.right_mem]
  simp [h]

instance Loopless.union [G.Loopless] [H.Loopless] : (G ∪ H).Loopless where
  not_isLoopAt := by simp [union_isLoopAt_iff]

lemma Compatible.loopless_union_iff (hGH : G.Compatible H) :
    (G ∪ H).Loopless ↔ G.Loopless ∧ H.Loopless :=
  ⟨fun h ↦ ⟨h.mono (G.left_le_union H), h.mono hGH.right_le_union⟩,
    fun h ↦ @Loopless.union _ _ _ _ h.1 h.2⟩

/-- Maximally loopless subgraph of `G`. -/
@[simps! vertexSet]
def loopRemove (G : Graph α β) : Graph α β := G ↾ {e | ∀ x, ¬ G.IsLoopAt e x}

instance : (loopRemove G).Loopless where
  not_isLoopAt e x := by
    simp only [loopRemove, restrict_isLoopAt, mem_ofPred_eq, not_and, not_forall, not_not]
    exact fun h ↦ ⟨x, h⟩

lemma loopRemove_le (G : Graph α β) : loopRemove G ≤ G := restrict_le

lemma loopRemove_isSpanningSubgraph (G : Graph α β) : loopRemove G ≤s G :=
  restrict_isSpanningSubgraph

lemma loopRemove_deleteEdges (G : Graph α β) : loopRemove G = G ＼ ⋃ x ∈ V(G), G.loopSet x := by
  rw [loopRemove, ← restrict_inter_edgeSet, ← restrict_edgeSet_sdiff_eq_deleteEdges, inter_comm]
  apply congrArg
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff, mem_iUnion, mem_loopSet, exists_prop,
    not_exists, not_and, and_congr_right_iff]
  exact fun he ↦ ⟨fun h v hv ↦ h v, fun h v hv ↦ h v hv.left_mem hv⟩

@[simp]
lemma loopRemove_edgeSet : E(loopRemove G) = {e ∈ E(G) | ∀ x, ¬ G.IsLoopAt e x} := by
  simp only [loopRemove, edgeSet_restrict]
  rw [ofPred_and]
  rfl

lemma loopRemove_edgeSet_diff : E(loopRemove G) = E(G) \ (⋃ x ∈ V(G), G.loopSet x) := by
  rw [loopRemove_deleteEdges, edgeSet_deleteEdges]

@[simp]
lemma loopRemove_isLink : (loopRemove G).IsLink e x y ↔ G.IsLink e x y ∧ x ≠ y := by
  rw [and_comm]
  simp only [loopRemove, restrict_isLink, mem_ofPred_eq, ne_eq, and_congr_left_iff]
  intro h
  rw [iff_not_comm]
  simp only [not_forall, not_not]
  refine ⟨fun h' ↦ ⟨x, h' ▸ h⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hz.isLink_iff.mp h <;> rfl

/-- Proof that `loopRemove` is the maximally loopless subgraph of `G`. -/
lemma le_loopRemove [H.Loopless] (h : H ≤ G) : H ≤ loopRemove G where
  vertexSet_mono := by simp [vertexSet_mono h]
  isLink_mono e x y he := by
    rw [loopRemove_isLink]
    refine ⟨he.of_le h, he.ne⟩

@[simp]
lemma loopRemove_eq [G.Loopless] : loopRemove G = G :=
  (loopRemove_le G).antisymm (le_loopRemove le_rfl)

@[simp]
lemma loopRemove_eq_iff [G.Loopless] : loopRemove G = G ↔ G.Loopless :=
  ⟨fun _ ↦ ‹G.Loopless›, fun _ ↦ loopRemove_eq⟩

lemma IsPath.loopRemove (hP : G.IsPath P) : (loopRemove G).IsPath P := by
  induction P with
  | nil => simp_all
  | cons x e w ih =>
    simp_all only [cons_isPath_iff, loopRemove_isLink, ne_eq, true_and, not_false_eq_true, and_true,
      forall_const]
    rintro rfl
    exact hP.2.2 first_mem

lemma loopRemove_isSpanningSubgraph_deleteEdges_isLoopAt (G : Graph α β) (x : α) :
    loopRemove G ≤s (G ＼ {e | G.IsLoopAt e x}) := by
  rw [← restrict_edgeSet_sdiff_eq_deleteEdges]
  apply restrict_isSpanningSubgraph_restrict
  intro e ⟨he, hel⟩
  use he, he, hel x

lemma loopRemove_le_deleteEdges_isLoopAt (G : Graph α β) (x : α) :
    loopRemove G ≤ (G ＼ {e | G.IsLoopAt e x}) :=
  G.loopRemove_isSpanningSubgraph_deleteEdges_isLoopAt x |>.le

lemma IsLoopAt.loopRemove_isSpanningSubgraph_deleteEdges (h : G.IsLoopAt e x) :
    loopRemove G ≤s (G ＼ {e}) :=
  G.loopRemove_isSpanningSubgraph_deleteEdges_isLoopAt x |>.trans
  <| G.deleteEdges_isSpanningSubgraph_anti_right <| by simpa

lemma IsLoopAt.loopRemove_le_deleteEdges (h : G.IsLoopAt e x) : loopRemove G ≤ (G ＼ {e}) :=
  h.loopRemove_isSpanningSubgraph_deleteEdges.le

section Simple

/-- A `Simple` graph is a `Loopless` graph where no pair of vertices
are the ends of more than one edge. -/
@[mk_iff]
class Simple (G : Graph α β) : Prop extends G.Loopless where
  eq_of_isLink : ∀ ⦃e f x y⦄, G.IsLink e x y → G.IsLink f x y → e = f

variable [G.Simple]

lemma IsLink.unique_edge (h : G.IsLink e x y) (h' : G.IsLink f x y) : e = f :=
  Simple.eq_of_isLink h h'

lemma ends_injective (G : Graph α β) [G.Simple] : Function.Injective G.ends := by
  intro ⟨e, he⟩ ⟨f, hf⟩ hef
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  obtain ⟨z, w, hzw⟩ := exists_isLink_of_mem_edgeSet hf
  simp only [hxy.ends_eq, hzw.ends_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Subtype.mk.injEq,
    Prod.swap_prod_mk] at hef
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hef
  · simp [hxy.unique_edge hzw]
  simp [hxy.unique_edge hzw.symm]

omit [G.Simple] in
lemma Simple.mono (hG : G.Simple) (hle : H ≤ G) : H.Simple where
  not_isLoopAt e x := by simp [hG.toLoopless.mono hle]
  eq_of_isLink e f x y he hf := (he.of_le hle).unique_edge (hf.of_le hle)

instance : (G ↾ F).Simple := ‹G.Simple›.mono restrict_le
instance : (G ＼ F).Simple := ‹G.Simple›.mono deleteEdges_le
instance : (G - X).Simple := ‹G.Simple›.mono deleteVerts_le

instance : G[X].Simple where
  eq_of_isLink e f x y := by
    simp only [induce_isLink, and_imp]
    exact fun h _ _ h' _ _ ↦ h.unique_edge h'

instance (V : Set α) : (Graph.noEdge V β).Simple where
  not_isLoopAt := by simp
  eq_of_isLink := by simp

lemma singleEdge_simple (hne : x ≠ y) (e : β) : (Graph.singleEdge x y e).Simple where
  not_isLoopAt f z := by
    simp only [← isLink_self_iff, singleEdge_isLink, not_and, not_or]
    aesop
  eq_of_isLink := by aesop

@[simp]
lemma singleEdge_simple_iff : (Graph.singleEdge x y e).Simple ↔ x ≠ y := by
  refine ⟨fun h hxy ↦ h.not_isLoopAt (e := e) (x := x) ?_, fun h ↦ singleEdge_simple h e⟩
  rw [IsLoopAt, singleEdge_isLink_iff, hxy, and_iff_left rfl]

@[simp]
lemma singleEdge_loopless_iff : (Graph.singleEdge x y e).Loopless ↔ x ≠ y := by
  refine ⟨fun h hxy ↦ h.not_isLoopAt (e := e) (x := x) ?_,
    fun h ↦ (singleEdge_simple h e).toLoopless⟩
  rw [IsLoopAt, singleEdge_isLink_iff, hxy, and_iff_left rfl]

@[simp]
instance noEdge_simple {X : Set α} {β : Type*} : (noEdge X β).Simple := by
  simp [simple_iff]

noncomputable def adjIncFun (G : Graph α β) (x : α) : N(G, x) → E(G, x) :=
  fun y ↦ ⟨y.2.choose, _, y.2.choose_spec⟩

lemma adjIncFun_injective (G : Graph α β) (x : α) : Function.Injective (G.adjIncFun x) := by
  intro y z hyz
  have hy : G.IsLink (adjIncFun G x y) x y := y.2.choose_spec
  have hz : G.IsLink (adjIncFun G x y) x z := hyz ▸ z.2.choose_spec
  exact SetCoe.ext <| hz.isLink_iff_eq.mp hy

/-- In a simple graph, the bijection between edges at `x` and neighbours of `x`. -/
noncomputable def incAdjEquiv (G : Graph α β) [G.Simple] (x : α) :
    E(G, x) ≃ N(G, x) where
  toFun e := ⟨e.2.choose, _, e.2.choose_spec⟩
  invFun y := G.adjIncFun x y
  left_inv := by
    rintro ⟨e, he⟩
    simp only [adjIncFun]
    generalize_proofs h h'
    exact Subtype.ext (h.choose_spec.unique_edge h'.choose_spec).symm
  right_inv := by
    rintro ⟨y, hy⟩
    simp only [adjIncFun]
    generalize_proofs h h'
    exact Subtype.ext (h.choose_spec.right_unique h'.choose_spec).symm

@[simp]
lemma isLink_incAdjEquiv (e : E(G, x)) : G.IsLink e.1 x (G.incAdjEquiv x e) := by
  simp only [incAdjEquiv, Equiv.coe_fn_mk]
  generalize_proofs h
  exact h.choose_spec

@[simp]
lemma adj_incAdjEquiv (e : E(G, x)) : G.Adj x (G.incAdjEquiv x e) :=
  (isLink_incAdjEquiv e).adj

@[simp]
lemma isLink_incAdjEquiv_symm (y : N(G, x)) : G.IsLink ((G.incAdjEquiv x).symm y) x y := by
  simp only [incAdjEquiv, Equiv.coe_fn_symm_mk, adjIncFun]
  generalize_proofs h
  exact h.choose_spec

@[simp]
lemma inc_incAdjEquiv_symm (y : N(G, x)) : G.Inc ((G.incAdjEquiv x).symm y) x :=
  (isLink_incAdjEquiv_symm y).inc_left

@[simp]
lemma encard_incEdges (G : Graph α β) [G.Simple] (x : α) : E(G, x).encard = N(G, x).encard :=
  ENat.card_congr (G.incAdjEquiv x)

/-! ### Operations -/

lemma Simple.union [H.Simple] (h : ∀ ⦃e f x y⦄, G.IsLink e x y → H.IsLink f x y → e = f) :
    (G ∪ H).Simple where
  eq_of_isLink e f x y he hf := by
    rw [union_isLink_iff] at he hf
    obtain hf | hf := hf
    · obtain he | he := he
      · exact he.unique_edge hf
      rw [h hf he.1]
    obtain he | he := he
    · exact h he hf.1
    exact he.1.unique_edge hf.1

omit [G.Simple]

lemma Compatible.simple_union_iff (hGH : G.Compatible H) : (G ∪ H).Simple ↔ G.Simple ∧ H.Simple ∧
    ∀ ⦃e f x y⦄, G.IsLink e x y → H.IsLink f x y → e = f :=
  ⟨fun h ↦ ⟨h.mono (G.left_le_union H), h.mono hGH.right_le_union, fun _ _ _ _ hG hH ↦
    h.eq_of_isLink (hGH.union_isLink_iff.2 (.inl hG)) (hGH.union_isLink_iff.2 (.inr hH))⟩,
    fun h ↦ @Simple.union _ _ _ _ h.1 h.2.1 h.2.2⟩

lemma Compatible.simple_union_iff_of_subsingleton_inter (hGH : G.Compatible H)
    (hss : (V(G) ∩ V(H)).Subsingleton) : (G ∪ H).Simple ↔ G.Simple ∧ H.Simple := by
  rw [hGH.simple_union_iff, and_congr_right_iff, and_iff_left_iff_imp]
  refine fun hG hH e f x y he hf ↦ ?_
  obtain rfl : x = y := hss ⟨he.left_mem, hf.left_mem⟩ ⟨he.right_mem, hf.right_mem⟩
  exact False.elim <| hG.not_isLoopAt e x he

lemma IsPath.toGraph_simple {P : WList α β} (hP : G.IsPath P) : P.toGraph.Simple := by
  induction hP.isWalk with
  | @nil x hx => simp
  | @cons x e P hP' h ih =>
    simp only [cons_isPath_iff] at hP
    refine @Simple.union _ _ _ _ (ih hP.2.1) (singleEdge_simple (by grind) _) ?_
    simp only [singleEdge_isLink, and_imp]
    rintro e' f x' y he' rfl (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact False.elim <| hP.2.2 (by simpa using he'.left_mem)
    exact False.elim <| hP.2.2 (by simpa using he'.right_mem)

lemma IsCyclicWalk.toGraph_loopless_iff {C : WList α β} (hC : G.IsCyclicWalk C) :
    C.toGraph.Loopless ↔ C.length ≠ 1 := by
  refine ⟨fun h hC1 ↦ ?_, fun h ↦ ?_⟩
  · rw [length_eq_one_iff hC] at hC1
    obtain ⟨x, e, rfl⟩ := hC1
    simpa [← isLink_self_iff, union_isLink_iff] using h.not_isLoopAt e x
  cases C with
  | nil u => simp
  | cons u e C =>
    simp only [toGraph_cons]
    have hsimp : C.toGraph.Simple := by simpa using hC.tail_isPath.toGraph_simple
    refine @Loopless.union _ _ _ _ _ <| (singleEdge_simple ?_ e).toLoopless
    rintro rfl
    obtain ⟨v, f, w', rfl⟩ := Nonempty.exists_cons (by simpa using h)
    simpa [List.dropLast_cons_of_ne_nil w'.vertex_ne_nil] using hC.dropLast_isPath.nodup

lemma IsCyclicWalk.toGraph_simple_iff {C : WList α β} (hC : G.IsCyclicWalk C) :
    C.toGraph.Simple ↔ 3 ≤ C.length := by
  refine ⟨fun h ↦ ?_, fun hlen ↦ ?_⟩
  · by_contra! hlen
    have h2 : C.length = 2 := by
      have := (hC.nonempty.nontrivial_of_length_ne_one
        (hC.toGraph_loopless_iff.1 h.toLoopless)).two_le_length
      omega
    obtain ⟨x, y, e, f, -, hne, rfl⟩ := hC.length_eq_two_iff.mp h2
    refine hne <| @Simple.eq_of_isLink _ _ _ h e f x y ?_ ?_
    · rw [hC.isWalk.wellFormed.toGraph_isLink]
      exact WList.IsLink.cons_left ..
    · rw [hC.isWalk.wellFormed.toGraph_isLink]
      exact ((WList.IsLink.cons_left y f _).cons x e).symm
  cases hC.nonempty with | cons x e W =>
  have hP : G.IsPath W := by simpa using hC.tail_isPath
  have hnt : W.Nontrivial := by
    rw [← two_le_length_iff]
    simp only [cons_length] at hlen
    omega
  rw [toGraph_cons]
  refine @Simple.union _ _ _ _ hP.toGraph_simple (singleEdge_simple ?_ e) ?_
  · rintro rfl
    cases hP.first_eq_last_iff.mp (by simpa using hC.isClosed)
    simp at hnt
  simp only [singleEdge_isLink, and_imp]
  rintro e' f x' y he' rfl (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rw [hP.isWalk.wellFormed.toGraph_isLink] at he'
  · exact (hP.not_nontrivial_of_isLink rfl hC.isClosed.symm he' (.inr rfl) (.inl rfl) hnt).elim
  exact (hP.not_nontrivial_of_isLink rfl hC.isClosed.symm he' (.inl rfl) (.inr rfl) hnt).elim

lemma IsCyclicWalk.three_le_length_of_simple [G.Simple] (hC : G.IsCyclicWalk P) : 3 ≤ P.length :=
  hC.toGraph_simple_iff.mp <| Simple.mono ‹_› hC.isWalk.toGraph_le

end Simple

/-! ### Small Graphs -/

lemma eq_banana [G.Loopless] (hV : V(G) = {a,b}) : G = banana a b E(G) := by
  refine Graph.ext_inc (by simpa) fun e x ↦ ?_
  simp only [banana_inc]
  refine ⟨fun h ↦ ⟨h.edge_mem, by
    simpa using (show x ∈ ({a, b} : Set α) from hV ▸ h.vertex_mem)⟩, ?_⟩
  suffices aux : ∀ c, V(G) = {x,c} → e ∈ E(G) → G.Inc e x by
    rintro ⟨he, rfl | rfl⟩
    · exact aux _ hV he
    exact aux _ (pair_comm _ _ ▸ hV) he
  intro c hC he
  obtain ⟨z,w, hezw⟩ := exists_isLink_of_mem_edgeSet he
  obtain rfl | hzx := eq_or_ne z x
  · exact hezw.inc_left
  obtain rfl | hwx := eq_or_ne w x
  · exact hezw.inc_right
  have h1 := hC ▸ hezw.left_mem
  have h2 := hC ▸ hezw.right_mem
  obtain rfl : z = c := by simpa [hzx] using h1
  obtain rfl : w = z := by simpa [hwx] using h2
  exact (hezw.adj.ne rfl).elim

lemma exists_eq_banana [G.Loopless] (hV : V(G) = {a,b}) : ∃ F, G = banana a b F :=
  ⟨_, eq_banana hV⟩

lemma exists_eq_banana_of_encard [G.Loopless] (hV : V(G).encard = 2) :
    ∃ a b F, a ≠ b ∧ G = banana a b F := by
  obtain ⟨a, b, hab, hV⟩ := encard_eq_two.1 hV
  exact ⟨a, b, E(G), hab, eq_banana hV⟩

lemma banana_loopless (hab : a ≠ b) (F : Set α) : (banana a b F).Loopless where
  not_isLoopAt e x := by simp [hab]

instance lineGraph_simple : L(G).Simple where
  not_isLoopAt e x h := by
    unfold IsLoopAt at h
    simp [-isLink_self_iff] at h
  eq_of_isLink e f x y he hf := by
    obtain ⟨rfl, hne, h⟩ := he
    obtain ⟨rfl, -, h'⟩ := hf
    rfl

instance mixedLineGraph_simple : L'(G).Simple where
  not_isLoopAt ab x h := by
    unfold IsLoopAt at h
    cases x <;> simp [-isLink_self_iff] at h
  eq_of_isLink e f x y h1 h2 := by
    cases e
    cases f
    rw [mixedLineGraph_isLink] at h1 h2
    rw [← h1.2] at h2
    simp_all

instance completeGraph_simple {n : ℕ} : (CompleteGraph n).Simple where
  not_isLoopAt e x := by
    rintro ⟨-, hx, hne, rfl⟩
    exact hne rfl
  eq_of_isLink e f x y he hf := by grind

instance completeBipartiteGraph_simple {m n : ℕ} : (CompleteBipartiteGraph m n).Simple where
  not_isLoopAt e x := by rintro ⟨_, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h
  eq_of_isLink := by
    rintro e f x y ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, _, ⟨h, h'⟩ | ⟨h, h'⟩⟩ <;>
      simp_all [Prod.ext_iff]

@[simp↓]
lemma encard_setLinkEdges_singleton_compl_completeGraph (n : ℕ) (x : ℕ) (hx : x < n) :
    E(CompleteGraph n, {x}, V(CompleteGraph n) \ {x}).encard = n - 1 := by
  rw [setLinkEdges_singleton_compl_eq_incEdges, encard_incEdges,
    encard_neighbors_completeGraph _ _ hx, ENat.natCast_sub, Nat.cast_one]

/-- `G` is a simplefication of `H` if `G` is maximally simple subgraph of `H`. -/
def IsSimpleficationOf (G H : Graph α β) : Prop := Maximal (fun G ↦ G.Simple ∧ G ≤ H) G

lemma IsSimpleficationOf.simple (h : G.IsSimpleficationOf H) : G.Simple := h.1.1

lemma IsSimpleficationOf.le (h : G.IsSimpleficationOf H) : G ≤ H := h.1.2

lemma IsSimpleficationOf.isSpanningSubgraph (h : G.IsSimpleficationOf H) : G ≤s H := by
  refine IsSpanningSubgraph.mk' (h.le.vertexSet_mono.antisymm fun x hx ↦ ?_) h.le.isLink_mono
  by_contra hxG
  let G' := G ∪ Graph.noEdge {x} β
  have hG' : G'.Simple ∧ G' ≤ H := ⟨h.simple.union fun _ _ _ _ _ hf ↦ (by simp at hf),
    Graph.union_le h.le ⟨by simpa [vertexSet_noEdge], by simp⟩⟩
  exact hxG <| (h.2 hG' (Graph.left_le_union ..)).vertexSet_mono <| by
    simp [G', vertexSet_union, vertexSet_noEdge]

lemma IsSimpleficationOf.adj_iff (h : G.IsSimpleficationOf H) (hne : x ≠ y) :
    G.Adj x y ↔ H.Adj x y := by
  refine ⟨fun hxy ↦ hxy.of_le h.le, fun ⟨e, he⟩ ↦ by_contra fun hna ↦ ?_⟩
  have hG' : (G.addEdge e x y).Simple ∧ G.addEdge e x y ≤ H := by
    have := singleEdge_simple hne e
    have := h.simple
    refine ⟨Simple.union fun e' f a b he' hf ↦ ?_, addEdge_le h.le he⟩
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he'
    · exact (hna hf.adj).elim
    exact (hna hf.adj.symm).elim
  exact hna ((addEdge_isLink G e x y).of_le
    (h.2 hG' (le_addEdge <| fun he' ↦ hna ⟨e, he.of_le_of_mem h.le he'⟩))).adj

@[gcongr]
lemma IsSimpleficationOf.induce (h : G.IsSimpleficationOf H) (X : Set α) :
    G[X].IsSimpleficationOf H[X] := by
  have hV : V(G) = V(H) := h.isSpanningSubgraph.vertexSet_eq
  have := h.simple
  refine ⟨⟨inferInstance, induce_mono_left h.le X⟩, fun H' ⟨hH', hH'le⟩ hle ↦ ?_⟩
  have hH'Gle : H'[V(G)] ≤ H := ⟨by simp [hV], fun _ _ _ he ↦ (he.1.of_le hH'le).1⟩
  have hG' : (G ∪ H'[V(G)]).Simple ∧ G ∪ H'[V(G)] ≤ H := ⟨Simple.union fun e f x y he hf ↦
    ((hle.isLink_mono ⟨he, hH'le.vertexSet_mono hf.1.left_mem,
    hH'le.vertexSet_mono hf.1.right_mem⟩).unique_edge hf.1), Graph.union_le h.le hH'Gle⟩
  refine ⟨hH'le.vertexSet_mono, fun e x y he ↦ ?_⟩
  have heX := he.of_le hH'le
  exact ⟨(compatible_of_le_le h.le hH'Gle).right_le_union.trans (h.2 hG' (Graph.left_le_union ..))
    |>.isLink_mono ⟨he, hV ▸ heX.1.left_mem, hV ▸ heX.1.right_mem⟩, heX.2.1, heX.2.2⟩

@[gcongr]
lemma IsSimpleficationOf.deleteVerts (h : G.IsSimpleficationOf H) (X : Set α) :
    (G - X).IsSimpleficationOf (H - X) := by
  rw [deleteVerts_def, deleteVerts_def, h.isSpanningSubgraph.vertexSet_eq]
  exact h.induce _

section Simplify

variable {φ : β → β}

@[simps! vertexSet]
def simplify (G : Graph α β) (φ : β → β) : Graph α β := G.loopRemove ↾ (φ '' E(G))

lemma simplify_isSpanningSubgraph : G.simplify φ ≤s G :=
  restrict_isSpanningSubgraph.trans G.loopRemove_isSpanningSubgraph

lemma simplify_le : G.simplify φ ≤ G := simplify_isSpanningSubgraph.le

lemma simplify_isLink : (G.simplify φ).IsLink e x y ↔ e ∈ φ '' E(G) ∧ G.IsLink e x y ∧ x ≠ y := by
  simp [simplify, restrict_isLink, loopRemove_isLink]

lemma simplify_edgeSet_diff (hφ : G.parallelClasses.IsRepFun φ) :
    E(G.simplify φ) = φ '' E(G) \ ⋃ x ∈ V(G), G.loopSet x := by
  simp only [simplify, edgeSet_restrict, loopRemove_edgeSet_diff]
  ext e
  simp only [mem_inter_iff, mem_sdiff, mem_iUnion, mem_loopSet, exists_prop, and_comm, not_exists,
    not_and, mem_image, and_congr_right_iff, and_iff_right_iff_imp, forall_exists_index, and_imp]
  rintro f rfl hf h
  simpa using hφ.apply_mem (by simpa using hf)

lemma simplify_edgeSet (hφ : G.parallelClasses.IsRepFun φ) :
    E(G.simplify φ) = φ '' (E(G) \ (⋃ x ∈ V(G), G.loopSet x)) := by
  ext e
  rw [simplify_edgeSet_diff hφ]
  simp only [mem_sdiff, mem_image, and_comm, mem_iUnion, mem_loopSet, exists_prop, not_exists,
    not_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨f, rfl, hf⟩, h⟩
    use f, rfl, hf
    have hfφ : G.parallelClasses f (φ f):= by simpa [hf] using hφ.rel_apply (a := f)
    simp only [parallelClasses, Partition.rel_ofRel_eq] at hfφ
    simp_rw [IsLoopAt, hfφ.isLink_eq]
    exact h
  rintro ⟨f, rfl, hf, h⟩
  use ⟨f, rfl, hf⟩
  have hfφ : G.parallelClasses f (φ f) := by simpa [hf] using hφ.rel_apply (a := f)
  simp only [parallelClasses, Partition.rel_ofRel_eq] at hfφ
  simp_rw [IsLoopAt, ← hfφ.isLink_eq]
  exact h

lemma simplify_eq_restrict (hφ : G.parallelClasses.IsRepFun φ) :
    G.simplify φ = G ↾ φ '' (E(G) \ (⋃ x ∈ V(G), G.loopSet x)) := by
  refine G.ext_of_le_le (restrict_le.trans <| loopRemove_le G) restrict_le ?_ ?_
  · simp [simplify]
  rw [simplify_edgeSet hφ, edgeSet_restrict, eq_comm, inter_eq_right]
  exact (image_mono sdiff_subset).trans <| hφ.image_subset (by simp [parallelClasses_supp])

lemma simplify_simple (hφ : G.parallelClasses.IsRepFun φ) : (G.simplify φ).Simple where
  not_isLoopAt e x h := by
    rw [← isLink_self_iff, simplify_isLink] at h
    exact h.2.2 rfl
  eq_of_isLink e f x y he hf := by
    rw [simplify_isLink] at he hf
    have hef : G.parallel e f := ⟨he.2.1.edge_mem, hf.2.1.edge_mem, by
      ext u v
      rw [he.2.1.isLink_iff_sym2_eq, hf.2.1.isLink_iff_sym2_eq]⟩
    have hφef : φ e = φ f :=
      hφ.apply_eq_apply (by simpa [parallelClasses, Partition.rel_ofRel_eq] using hef)
    obtain ⟨e₀, -, rfl⟩ := he.1
    obtain ⟨f₀, -, rfl⟩ := hf.1
    simpa [hφ.idem] using hφef

lemma simplify_isSimpleficationOf (hφ : G.parallelClasses.IsRepFun φ) :
    (G.simplify φ).IsSimpleficationOf G := by
  refine ⟨⟨simplify_simple hφ, simplify_le⟩, fun H ⟨hH, hHle⟩ hle ↦ ?_⟩
  rw [simplify, le_restrict_iff]
  refine ⟨le_loopRemove hHle, fun e he ↦ ?_⟩
  have heG := hHle.edgeSet_mono he
  have hpar : G.parallel e (φ e) := by
    simpa [parallelClasses, Partition.rel_ofRel_eq] using hφ.rel_apply (by simpa using heG)
  have hφe : φ e ∈ E(G.simplify φ) := by
    rw [simplify_edgeSet_diff hφ]
    refine ⟨⟨e, heG, rfl⟩, ?_⟩
    simp only [mem_iUnion, mem_loopSet, exists_prop, not_exists, not_and]
    intro x _ hloop
    change G.IsLink (φ e) x x at hloop
    exact hH.not_isLoopAt e x <| (hpar.isLink_eq ▸ hloop).of_le_of_mem hHle he
  obtain ⟨x, y, hex⟩ := exists_isLink_of_mem_edgeSet he
  exact ⟨e, heG, (hex.unique_edge <|
    ((hpar.isLink_eq ▸ hex.of_le hHle).of_le_of_mem simplify_le hφe).of_le hle).symm⟩

lemma exists_isSimpleficationOf_of_le (h : G ≤ H) [G.Simple] :
    ∃ G', G ≤ G' ∧ G'.IsSimpleficationOf H := by
  obtain ⟨φ, hφ, hφid⟩ := H.parallelClasses.exists_extend_partial' (t := E(G))
    (fun e f he hf hef ↦ by
      simp only [parallelClasses, Partition.rel_ofRel_eq] at hef
      obtain ⟨x, y, hex⟩ := exists_isLink_of_mem_edgeSet he
      exact hex.unique_edge <| (hef.isLink_eq ▸ hex.of_le h).of_le_of_mem h hf)
  refine ⟨H.simplify φ, ?_, simplify_isSimpleficationOf hφ⟩
  rw [simplify, le_restrict_iff]
  exact ⟨le_loopRemove h, fun e he ↦ ⟨e, h.edgeSet_mono he, hφid he⟩⟩

lemma IsCyclicWalk.nontrivial_of_loopless [G.Loopless] (hC : G.IsCyclicWalk P) : P.Nontrivial := by
  refine hC.loop_or_nontrivial.elim ?_ id
  rintro ⟨x, e, rfl⟩
  simpa using cons_isTrail_iff.1 hC.isTrail

section Map

variable {α' β' : Type*}

lemma map_loopless_iff {φ : α → α'} {G : Graph α β} :
    (G.map φ).Loopless ↔ ∀ x y, G.Adj x y → φ x ≠ φ y := by
  simp +contextual only [loopless_iff_forall_ne_of_adj, map_adj_iff, ne_eq, forall_exists_index,
    and_imp]
  refine ⟨fun h x y hxy hxy' ↦ h _ _ _ _ hxy rfl rfl hxy', ?_⟩
  rintro h _ _ x y hxy rfl rfl hxy'
  exact h x y hxy hxy'

lemma Loopless.map (hG : G.Loopless) {φ : α → α'} (hφ : InjOn φ V(G)) : (G.map φ).Loopless := by
  refine ⟨fun e x ⟨a, b, h, hab, h'⟩ ↦ hG.not_isLoopAt e a ?_⟩
  rwa [← (hφ.eq_iff h.left_mem h.right_mem).1 (hab.symm.trans h')] at h

lemma map_loopless_iff_of_injOn {φ : α → α'} (hφ : InjOn φ V(G)) :
    (G.map φ).Loopless ↔ G.Loopless := by
  refine ⟨fun h ↦ loopless_iff_forall_ne_of_adj.2 fun x y h' hxy ↦ ?_, fun h ↦ h.map hφ⟩
  rw [map_loopless_iff] at h
  grind

@[simp]
lemma edgeMap_loopless_iff {φ : β → β'} {hφ} : (G.edgeMap φ hφ).Loopless ↔ G.Loopless := by
  simp [loopless_iff_forall_ne_of_adj]

lemma map_simple_iff {φ : α → α'} : (G.map φ).Simple ↔ ((∀ x y, G.Adj x y → φ x ≠ φ y) ∧
    (∀ e x y e' x' y', G.IsLink e x y → G.IsLink e' x' y' → φ x = φ x' → φ y = φ y' → e = e')) := by
  simp only [simple_iff, map_loopless_iff, Adj, ne_eq, forall_exists_index, map_isLink, and_imp,
    and_congr_right_iff]
  refine fun hl ↦ ⟨fun h e x y e' x' y' he he' hx hy ↦ h _ _ he rfl rfl _ _ he' hx hy, ?_⟩
  rintro h e e' _ _ x y he rfl rfl x' y' he' hx hy
  exact h _ _ _ _ _ _ he he' hx hy

lemma map_simple_iff_of_injOn {φ : α → α'} (hφ : InjOn φ V(G)) : (G.map φ).Simple ↔ G.Simple := by
  rw [map_simple_iff, ← map_loopless_iff, map_loopless_iff_of_injOn hφ, simple_iff,
    and_congr_right_iff]
  refine fun hl ↦ ⟨fun h e e' x y he he' ↦ h _ _ _ _ _ _ he he' rfl rfl,
    fun h e x y e' x' y' he he' hx hy ↦ ?_⟩
  rw [hφ.eq_iff he.left_mem he'.left_mem] at hx
  rw [hφ.eq_iff he.right_mem he'.right_mem] at hy
  grind

lemma edgeMap_simple_iff {φ : β → β'} {hφ} : (G.edgeMap φ hφ).Simple ↔
    G.Loopless ∧ ∀ x y e f, G.IsLink e x y → G.IsLink f x y → φ e = φ f := by
  simp only [simple_iff, edgeMap_loopless_iff, edgeMap_isLink, forall_exists_index, and_imp]
  grind

lemma edgeMap_simple_iff_of_injOn {φ : β → β'} {hφ} (hφ' : InjOn φ E(G)) :
    (G.edgeMap φ hφ).Simple ↔ G.Simple := by
  simp only [simple_iff, edgeMap_loopless_iff, edgeMap_isLink, forall_exists_index, and_imp,
    and_congr_right_iff]
  refine fun hl ↦ ⟨fun h e f x y he hf ↦ hφ' he.edge_mem hf.edge_mem <| h e rfl he f rfl hf, ?_⟩
  rintro h _ _ x y e rfl he f rfl hf
  rw [h he hf]

end Map

section Walk

variable {p q : WList α β}

lemma IsWalk.eq_of_vertex_eq [G.Simple] (hp : G.IsWalk p) (hq : G.IsWalk q)
    (heq : p.vertex = q.vertex) : p = q := by
  induction q generalizing p with
  | nil x => cases p <;> simp_all
  | cons x e w IH =>
    induction p with | nil u => simp_all | cons u e w ih =>
    simp_all only [cons_isWalk_iff, and_self, cons_vertex, List.cons.injEq, cons.injEq, and_true,
      true_and, forall_const, List.ne_cons_self, IsEmpty.forall_iff]
    exact hp.unique_edge hq.1

lemma IsWalk.vertexAttach_inj [G.Simple] (hp : G.IsWalk p) (hq : G.IsWalk q)
    (heq : hp.vertexAttach = hq.vertexAttach) : p = q := by
  apply congr_arg (List.map Subtype.val) at heq
  replace heq : p.vertex = q.vertex := by
    simpa [vertexAttach, p.vertex.unattach_attachWith, q.vertex.unattach_attachWith] using heq
  exact hp.eq_of_vertex_eq hq heq

lemma IsPath.vertexAttach_nodup (hp : G.IsPath p) : hp.isWalk.vertexAttach.Nodup :=
  List.nodup_attachWith .. |>.mpr hp.nodup

lemma IsTrail.edgeAttach_nodup (hp : G.IsTrail p) : hp.isWalk.edgeAttach.Nodup :=
  List.nodup_attachWith .. |>.mpr hp.edge_nodup

lemma IsTrail.length_le_encard (hp : G.IsTrail p) : p.length ≤ E(G).encard := by
  obtain eqTop | neTop := em $ E(G).encard = ⊤
  · simp_all
  simp only [encard_eq_top_iff, not_infinite] at neTop
  have : Fintype E(G) := neTop.fintype
  rw [← hp.isWalk.edgeAttach_length, ← Set.coe_fintypeCard]
  basify
  exact hp.edgeAttach_nodup.length_le_card

lemma IsTrail.edge_encard_eq_length (hp : G.IsTrail p) : E(p).encard = p.length := by
  classical
  rw [← p.length_edge, ← p.edgeSet_finite.cast_ncard_eq]
  basify
  change {e | e ∈ p.edge}.ncard = p.edge.length
  rw [← p.edge.toFinset_card_of_nodup hp.edge_nodup, ←p.edge.coe_toFinset, ncard_coe_finset]

lemma IsTrail.edge_ncard_eq_length (hp : G.IsTrail p) : E(p).ncard = p.length := by
  have := hp.edge_encard_eq_length
  rw [← p.edgeSet_finite.cast_ncard_eq] at this
  norm_cast at this

end Walk
