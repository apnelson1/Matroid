module

public import Matroid.GraphTheory.Graph.Forest
public import Matroid.GraphTheory.Graph.Independent

meta import Lean.Meta.Tactic.NormCast
import Mathlib.Tactic.Have
import Matroid.GraphTheory.Graph.Tree

@[expose] public section

variable {α β : Type*} {G H T : Graph α β} {u v x y z : α} {e e' f g : β} {S X : Set α} {F : Set β}
  {P C W : WList α β} {n : ℕ}

open Set WList Function

namespace Graph

/-- A bipartion of `G` is a partition of the vertex set into two parts such that every edge
crosses the partition. -/
structure Bipartition (G : Graph α β) where
  left : Set α
  right : Set α
  union_eq : left ∪ right = V(G)
  disjoint : Disjoint left right
  forall_edge : ∀ e ∈ E(G), ∃ x ∈ left, ∃ y ∈ right, G.IsLink e x y

variable {B : G.Bipartition}

namespace Bipartition

@[simps (attr := grind =)]
def symm (B : G.Bipartition) : G.Bipartition where
  left := B.right
  right := B.left
  union_eq := by rw [union_comm, B.union_eq]
  disjoint := B.disjoint.symm
  forall_edge e he := by
    obtain ⟨x, hx, y, hy, hxy⟩ := B.forall_edge e he
    exact ⟨y, hy, x, hx, hxy.symm⟩

lemma left_subset (B : G.Bipartition) : B.left ⊆ V(G) := by
  simp [← B.union_eq]

lemma right_subset (B : G.Bipartition) : B.right ⊆ V(G) := by
  simp [← B.union_eq]

lemma notMem_right {B : G.Bipartition} (hx : x ∈ B.left) : x ∉ B.right :=
  B.disjoint.notMem_of_mem_left hx

lemma notMem_left {B : G.Bipartition} (hx : x ∈ B.right) : x ∉ B.left :=
  B.disjoint.notMem_of_mem_right hx

lemma notMem_right_iff {B : G.Bipartition} (hxV : x ∈ V(G)) :
    x ∉ B.right ↔ x ∈ B.left := by
  refine ⟨fun h ↦ ?_, B.notMem_right⟩
  rwa [← B.union_eq, mem_union, or_iff_left h] at hxV

lemma notMem_left_iff {B : G.Bipartition} (hxV : x ∈ V(G)) :
    x ∉ B.left ↔ x ∈ B.right := by
  simpa using B.symm.notMem_right_iff hxV

/-- `B.Same x y` means that `x` and `y` are on the same side of `B`.
If `G` is connected, this is equivalent to `x` and `y` having even distance; see
 `Bipartiton.same_iff_dist_even`. -/
@[mk_iff]
protected structure Same (B : G.Bipartition) (x y : α) : Prop where
  left_mem : x ∈ V(G)
  right_mem : y ∈ V(G)
  mem_left_iff : x ∈ B.left ↔ y ∈ B.left

lemma Same.mem_right_iff {B : G.Bipartition} (h : B.Same x y) :
    x ∈ B.right ↔ y ∈ B.right := by
  rw [← B.notMem_left_iff h.left_mem, h.mem_left_iff, B.notMem_left_iff h.right_mem]

lemma Same.symm (h : B.Same x y) : B.Same y x where
  left_mem := h.right_mem
  right_mem := h.left_mem
  mem_left_iff := h.mem_left_iff.symm

lemma same_comm : B.Same x y ↔ B.Same y x :=
  ⟨.symm, .symm⟩

@[simp]
lemma same_self_iff : B.Same x x ↔ x ∈ V(G) := by
  simp [B.same_iff]

@[simp]
lemma symm_same : B.symm.Same = B.Same := by
  ext x y
  simp only [same_iff, symm_left, and_congr_right_iff]
  intro hx hy
  rw [← B.notMem_right_iff hx, ← B.notMem_right_iff hy, not_iff_not]

lemma same_of_mem_left_of_mem_left (hx : x ∈ B.left) (hy : y ∈ B.left) : B.Same x y :=
  ⟨B.left_subset hx, B.left_subset hy, by grind⟩

lemma same_of_mem_right_of_mem_right (hx : x ∈ B.right) (hy : y ∈ B.right) : B.Same x y := by
  rw [← B.symm_same]
  exact ⟨B.right_subset hx, B.right_subset hy, by grind⟩

/-- `B.Opp x y` means that `x` and `y` are on opposite sides of `B`.
If `G` is connected, this is equivalent to `x` and `y` having odd distance; see
 `Bipartiton.opp_iff_dist_odd`. -/
@[mk_iff]
protected structure Opp (B : G.Bipartition) (x y : α) : Prop where
  left_mem : x ∈ V(G)
  right_mem : y ∈ V(G)
  mem_left_iff : x ∈ B.left ↔ y ∈ B.right

lemma Opp.symm (h : B.Opp x y) : B.Opp y x where
  left_mem := h.right_mem
  right_mem := h.left_mem
  mem_left_iff := by
    rw [← B.notMem_right_iff h.right_mem, ← h.mem_left_iff, B.notMem_left_iff h.left_mem]

lemma opp_comm : B.Opp x y ↔ B.Opp y x :=
  ⟨.symm, .symm⟩

lemma Opp.mem_right_iff (h : B.Opp x y) : x ∈ B.right ↔ y ∈ B.left :=
  h.symm.mem_left_iff.symm

lemma not_opp_iff {B : G.Bipartition} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    ¬ B.Opp x y ↔ B.Same x y := by
  refine ⟨fun h ↦ ⟨hx, hy, ?_⟩, fun h h' ↦ ?_⟩
  · rwa [B.opp_iff, and_iff_right hx, and_iff_right hy, not_iff, not_iff_comm,
      B.notMem_right_iff hy, iff_comm] at h
  simp [B.same_iff, and_iff_right hx, and_iff_right hy, h'.mem_left_iff,
    ← B.notMem_left_iff hy] at h

lemma not_same_iff {B : G.Bipartition} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    ¬ B.Same x y ↔ B.Opp x y := by
  rw [not_iff_comm, B.not_opp_iff hx hy]

lemma Same.not_opp (hB : B.Same x y) : ¬ B.Opp x y := by
  rwa [B.not_opp_iff hB.left_mem hB.right_mem]

lemma Opp.not_same (hB : B.Opp x y) : ¬ B.Same x y := by
  rwa [B.not_same_iff hB.left_mem hB.right_mem]

lemma opp_of_adj (B : G.Bipartition) (hxy : G.Adj x y) : B.Opp x y := by
  obtain ⟨e, h⟩ := hxy
  obtain ⟨x', hx', y', hy', h'⟩ := B.forall_edge e h.edge_mem
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h.eq_and_eq_or_eq_and_eq h'
  · exact ⟨h.left_mem, h.right_mem, iff_of_true hx' hy'⟩
  refine ⟨h.left_mem, h.right_mem, iff_of_false ?_ ?_⟩
  · rwa [B.notMem_left_iff h.left_mem]
  rwa [B.notMem_right_iff h.right_mem]

lemma mem_right_of_mem_left_of_adj (B : G.Bipartition) (hx : x ∈ B.left)
    (hxy : G.Adj x y) : y ∈ B.right :=
  (B.opp_of_adj hxy).mem_left_iff.mp hx

lemma mem_left_of_mem_right_of_adj (B : G.Bipartition) (hx : x ∈ B.right)
    (hxy : G.Adj x y) : y ∈ B.left :=
  (B.opp_of_adj hxy).mem_right_iff.mp hx

lemma neighbor_subset_right_of_mem_left (B : G.Bipartition) (hx : x ∈ B.left) :
    N(G, x) ⊆ B.right := fun _ hy => B.mem_right_of_mem_left_of_adj hx hy

lemma neighbor_subset_left_of_mem_right (B : G.Bipartition) (hx : x ∈ B.right) :
    N(G, x) ⊆ B.left := fun _ hy => B.mem_left_of_mem_right_of_adj hx hy

lemma setNeighbor_subset_right_of_subset_left (B : G.Bipartition) {S : Set α}
    (hS : S ⊆ B.left) : N(G, S) ⊆ B.right := by
  rintro y ⟨_, x, hxS, hxy⟩
  exact B.mem_right_of_mem_left_of_adj (hS hxS) hxy

lemma setNeighbor_subset_left_of_subset_right (B : G.Bipartition) {S : Set α}
    (hS : S ⊆ B.right) : N(G, S) ⊆ B.left := by
  rintro y ⟨_, x, hxS, hxy⟩
  exact B.mem_left_of_mem_right_of_adj (hS hxS) hxy

@[simp]
lemma symm_opp : B.symm.Opp = B.Opp := by
  ext x y
  simp only [opp_iff, symm_left, symm_right, and_congr_right_iff]
  intro hx hy
  rw [← B.notMem_right_iff hx, ← B.notMem_right_iff hy]
  tauto

lemma Opp.trans (hxy : B.Opp x y) (hyz : B.Opp y z) : B.Same x z := by
  rw [B.same_iff, and_iff_right hxy.left_mem, and_iff_right hyz.right_mem, hxy.mem_left_iff,
    ← hyz.mem_right_iff]

lemma Same.trans (hxy : B.Same x y) (hyz : B.Same y z) : B.Same x z := by
  rw [B.same_iff, and_iff_right hxy.left_mem, and_iff_right hyz.right_mem, hxy.mem_left_iff,
    hyz.mem_left_iff]

lemma Same.not_adj (h : B.Same x y) : ¬ G.Adj x y := by
  wlog hx : x ∈ B.left generalizing B x y with aux
  · rw [B.notMem_left_iff h.left_mem] at hx
    exact aux (B.symm_same ▸ h) hx
  exact (h.not_opp <| B.opp_of_adj ·)

lemma opp_of_mem_left_of_mem_right (hx : x ∈ B.left) (hy : y ∈ B.right) : B.Opp x y :=
  ⟨B.left_subset hx, B.right_subset hy, by grind⟩

lemma opp_of_mem_right_of_mem_left (hx : x ∈ B.right) (hy : y ∈ B.left) : B.Opp x y := by
  rw [← B.symm_opp]
  exact ⟨B.right_subset hx, B.left_subset hy, by grind⟩

lemma left_pairwise_not_adj (B : G.Bipartition) : B.left.Pairwise fun x y ↦ ¬ G.Adj x y :=
  fun _ hx _ hy _ ↦ Same.not_adj <| same_of_mem_left_of_mem_left hx hy

lemma right_pairwise_not_adj (B : G.Bipartition) : B.right.Pairwise fun x y ↦ ¬ G.Adj x y :=
  fun _ hx _ hy _ ↦ Same.not_adj <| same_of_mem_right_of_mem_right hx hy

@[simp]
lemma not_opp_self (B : G.Bipartition) (x : α) : ¬ B.Opp x x :=
  fun ⟨hx, _, h⟩ ↦ by simp [← B.notMem_left_iff hx] at h

def of_isSpanningSubgraph (B : H.Bipartition) (hHG : H ≤s G)
    (h_isLink : ∀ ⦃x y e⦄, e ∉ E(H) → G.IsLink e x y → B.Opp x y) : G.Bipartition where
  left := B.left
  right := B.right
  union_eq := by rw [← hHG.vertexSet_eq, B.union_eq]
  disjoint := B.disjoint
  forall_edge e he := by
    by_cases heH : e ∈ E(H)
    · obtain ⟨x, hx, y, hy, hexy⟩ := B.forall_edge e heH
      exact ⟨x, hx, y, hy, hexy.of_le hHG.le⟩
    obtain ⟨x, y, hexy⟩ := exists_isLink_of_mem_edgeSet he
    obtain hx | hx := B.union_eq ▸ hHG.vertexSet_eq ▸ hexy.left_mem
    · exact ⟨x, hx, y, by rwa [← (h_isLink heH hexy).mem_left_iff], hexy⟩
    exact ⟨y, by rwa [← (h_isLink heH hexy).mem_right_iff], x, hx, hexy.symm⟩

def of_le (B : G.Bipartition) (hle : H ≤ G) : H.Bipartition := by
  refine ⟨B.left ∩ V(H), B.right ∩ V(H), ?_, ?_, ?_⟩
  · rw [← union_inter_distrib_right, B.union_eq,
      inter_eq_self_of_subset_right (vertexSet_mono hle)]
  · exact B.disjoint.mono inter_subset_left inter_subset_left
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := B.forall_edge e (edgeSet_mono hle he)
  replace hxy := hxy.of_le_of_mem hle he
  exact ⟨x, ⟨hx, hxy.left_mem⟩, y, ⟨hy, hxy.right_mem⟩, hxy⟩

def iUnion {ι : Type*} {H : ι → Graph α β} (B : ∀ i, (H i).Bipartition)
    (hdj : Pairwise (StronglyDisjoint on H)) :
    (Graph.iUnion H (hdj.mono fun _ _ h ↦ h.compatible)).Bipartition where
  left := ⋃ i, (B i).left
  right := ⋃ i, (B i).right
  union_eq := by simp +contextual [Bipartition.union_eq, ← iUnion_union_distrib]
  disjoint := by
    simp only [disjoint_iUnion_right, disjoint_iUnion_left]
    intro i j
    obtain rfl | hne := eq_or_ne i j
    · exact (B i).disjoint
    exact (hdj hne.symm).vertex.mono (B j).left_subset (B i).right_subset
  forall_edge e := by
    simp_rw [edgeSet_iUnion, mem_iUnion, iUnion_isLink, forall_exists_index]
    intro i he
    obtain ⟨x, hx, y, hy, hxy⟩ := (B i).forall_edge _ he
    exact ⟨x, ⟨i, hx⟩, y, ⟨i, hy⟩, ⟨i, hxy⟩⟩

def sUnion {s : Set (Graph α β)} (B : ∀ G ∈ s, G.Bipartition)
    (hs : s.Pairwise StronglyDisjoint) :
    (Graph.sUnion s (hs.mono' (by simp))).Bipartition where
  left := ⋃ G : s, (B G G.prop).left
  right := ⋃ G : s, (B G G.prop).right
  union_eq := by simp +contextual [Bipartition.union_eq, ← iUnion_union_distrib]
  disjoint := by
    simp only [iUnion_coe_set, disjoint_iUnion_right, disjoint_iUnion_left]
    intro G hG H hH
    obtain rfl | hne := eq_or_ne G H
    · exact (B G hG).disjoint
    exact (hs hH hG hne.symm).vertex.mono (B H hH).left_subset (B G hG).right_subset
  forall_edge e := by
    simp_rw [edgeSet_sUnion, mem_iUnion, sUnion_isLink, forall_exists_index]
    intro i hs hi
    obtain ⟨x, hx, y, hy, hxy⟩ := (B i hs).forall_edge _ hi
    exact ⟨x, ⟨⟨i, hs⟩, hx⟩, y, ⟨⟨i, hs⟩, hy⟩, ⟨i, hs, hxy⟩⟩

noncomputable def union (G H : Graph α β) (B₁ : G.Bipartition) (B₂ : H.Bipartition)
    (hGH : G.StronglyDisjoint H) : (G ∪ H).Bipartition := by
  rw [union_eq_sUnion]
  exact Bipartition.sUnion (B := fun i hi ↦ by
    by_cases h : i = G
    · subst h
      exact B₁
    simp only [mem_insert_iff, mem_singleton_iff] at hi
    obtain rfl : i = H ＼ E(G) := hi.resolve_left h
    exact B₂.of_le deleteEdges_le) (by
    rw [Set.pairwise_pair_of_symm]
    exact fun _ ↦ hGH.anti_right deleteEdges_le)

/-- Rather than switching the entire bipartition, we can switch the bipartition for the component
 containing `x`. -/
noncomputable def symm_on (B : G.Bipartition) (x : α) (_hx : x ∈ V(G)) : G.Bipartition := by
  -- Work componentwise, swapping only on the unique component containing `x`.
  set hs : G.Components.Pairwise Compatible :=
    (G.components_pairwise_stronglyDisjoint.mono' (fun A B hAB ↦ hAB.compatible))
  -- Build a bipartition on each component by restricting `B`, then swap on the one containing `x`.
  have hB : (Graph.sUnion G.Components hs).Bipartition := by
    refine Bipartition.sUnion (s := G.Components)
      (B := fun H hH => by
        have hHco : H.IsCompOf G := (mem_components_iff_isCompOf).1 hH
        by_cases hxH : x ∈ V(H)
        · exact (B.of_le hHco.le).symm
        · exact (B.of_le hHco.le))
      G.components_pairwise_stronglyDisjoint
  -- Transport back to `G` using `hG'`.
  exact G.eq_sUnion_components ▸ hB

lemma left_isIndependent (B : G.Bipartition) : G.IsIndependent B.left :=
  ⟨B.left_subset, B.left_pairwise_not_adj⟩

lemma right_isIndependent (B : G.Bipartition) : G.IsIndependent B.right :=
  ⟨B.right_subset, B.right_pairwise_not_adj⟩

lemma subset_left_isIndependent (h : S ⊆ B.left) : G.IsIndependent S :=
  B.left_isIndependent.mono h

lemma subset_right_isIndependent (h : S ⊆ B.right) : G.IsIndependent S :=
  B.right_isIndependent.mono h

lemma isMaxIndependent_encard_ge (B : G.Bipartition) (hS : G.IsMaxIndependent S) :
    V(G).encard ≤ 2 * S.encard := by
  rw [← B.union_eq, encard_union_eq B.disjoint]
  wlog hle : B.left.encard ≤ B.right.encard generalizing B with aux
  · simp only [not_le] at hle
    specialize aux B.symm hle.le
    simpa only [symm_left, symm_right, add_comm] using aux
  obtain h | h := Classical.em (S.encard = ⊤)
  · simp_all
  suffices : B.right.encard ≤ S.encard
  · bomega
  exact hS.2 _ B.right_isIndependent

lemma same_first_get_iff (B : G.Bipartition) {W : WList α β} (hW : G.IsWalk W) {n : ℕ}
    (hn : n ≤ W.length) : B.Same W.first (W.get n) ↔ Even n := by
  induction n with
  | zero => simp [hW.first_mem]
  | succ n IH =>
  · have hopp : B.Opp (W.get (n+1)) (W.get n) := by
      obtain ⟨e, hinc⟩ := W.exists_dInc_get_get_succ (n := n) (by simpa using hn)
      exact B.opp_of_adj (hW.isLink_of_dInc hinc).adj.symm
    rw [Nat.even_add_one, ← IH (by omega)]
    refine ⟨fun h h' ↦ (h.symm.trans h').not_opp hopp, fun h ↦ ?_⟩
    rw [not_same_iff hW.first_mem hopp.right_mem] at h
    exact h.trans hopp.symm

lemma opp_first_get_iff (B : G.Bipartition) (hW : G.IsWalk W) (hn : n ≤ W.length) :
    B.Opp W.first (W.get n) ↔ Odd n := by
  rw [← B.not_same_iff hW.first_mem (hW.vertexSet_subset <| W.get_mem n),
    B.same_first_get_iff hW hn, Nat.not_even_iff_odd]

lemma vertex_isChain_opp (B : G.Bipartition) (hW : G.IsWalk W) : W.vertex.IsChain (B.Opp · ·) := by
  induction hW with
  | nil _ => simp [WList.vertex]
  | @cons x e w hw hxy ih =>
    cases w with
    | nil y =>
      simp only [vertex, List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact B.opp_of_adj hxy.adj
    | cons y f w' =>
      have hop : B.Opp x y := by simpa using (B.opp_of_adj hxy.adj)
      simp only [vertex, List.isChain_cons_cons]
      refine ⟨hop, ?_⟩
      simpa using ih

lemma same_iff_even_dist (B : G.Bipartition) (hG : G.Connected) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    B.Same x y ↔ Even (G.dist x y) := by
  obtain ⟨P, hP, rfl, rfl⟩ := (hG.connBetween hx hy).exists_isShortestPath
  simp [← hP.length_eq_dist, ← B.same_first_get_iff hP.isPath.isWalk le_rfl]

lemma opp_iff_odd_dist (B : G.Bipartition) (hG : G.Connected) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    B.Opp x y ↔ Odd (G.dist x y) := by
  rw [← Nat.not_even_iff_odd, ← B.same_iff_even_dist hG hx hy, B.not_same_iff hx hy]

end Bipartition

/-- A graph with a bipartition is bipartite. -/
def Bipartite (G : Graph α β) : Prop := Nonempty G.Bipartition

lemma Bipartition.bipartite (B : G.Bipartition) : G.Bipartite :=
  ⟨B⟩

/-- A subgraph of a bipartite graph is bipartite -/
lemma Bipartite.of_le (hG : G.Bipartite) (hle : H ≤ G) : H.Bipartite := by
  obtain ⟨B⟩ := hG
  refine ⟨⟨B.left ∩ V(H), B.right ∩ V(H), ?_, ?_, fun e he ↦ ?_⟩⟩
  · rw [← union_inter_distrib_right, B.union_eq,
      inter_eq_self_of_subset_right (vertexSet_mono hle)]
  · exact B.disjoint.mono inter_subset_left inter_subset_left
  obtain ⟨x, hx, y, hy, hxy⟩ := B.forall_edge e (edgeSet_mono hle he)
  replace hxy := hxy.of_le_of_mem hle he
  exact ⟨x, ⟨hx, hxy.left_mem⟩, y, ⟨hy, hxy.right_mem⟩, hxy⟩

lemma Bipartite.loopless (hG : G.Bipartite) : G.Loopless where
  not_isLoopAt e v h := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hG.some.forall_edge e h.edge_mem
    have := hG.some.notMem_right (x := x)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy.eq_and_eq_or_eq_and_eq h <;> tauto

/-- A disjoint union of bipartite graphs is bipartite. -/
lemma iUnion_stronglyDisjoint_bipartite {ι : Type*} {H : ι → Graph α β}
    (hdj : Pairwise (StronglyDisjoint on H)) (hbp : ∀ i, Bipartite (H i)) :
    Bipartite <| Graph.iUnion H (hdj.mono fun _ _ h ↦ h.compatible) := by
  set B : ∀ i, (H i).Bipartition := fun i ↦ (hbp i).some
  exact ⟨Bipartition.iUnion B hdj⟩

lemma sUnion_stronglyDisjoint_bipartite {s : Set (Graph α β)} (hdj : s.Pairwise StronglyDisjoint)
    (hbp : ∀ G ∈ s, G.Bipartite) : Bipartite <| (Graph.sUnion s (hdj.mono' (by simp))) := by
  apply iUnion_stronglyDisjoint_bipartite
  · exact (pairwise_subtype_iff_pairwise_set s StronglyDisjoint).2 hdj
  simpa

lemma union_stronglyDisjoint_bipartite (hG : G.Bipartite) (hH : H.Bipartite)
    (hGH : G.StronglyDisjoint H) : (G ∪ H).Bipartite := by
  obtain ⟨B₁⟩ := hG
  obtain ⟨B₂⟩ := hH
  exact ⟨Bipartition.union G H B₁ B₂ hGH⟩

lemma bipartite_iff_forall_component :
    G.Bipartite ↔ ∀ (H : Graph α β), H.IsCompOf G → H.Bipartite := by
  refine ⟨fun h H hH ↦ h.of_le hH.le, fun h ↦ ?_⟩
  rw [G.eq_sUnion_components]
  exact sUnion_stronglyDisjoint_bipartite G.components_pairwise_stronglyDisjoint <| by simpa

/-- Every closed walk in a bipartite graph has an even number of edges. -/
lemma Bipartite.length_even_of_isWalk_isClosed (hG : G.Bipartite) (hC : G.IsWalk C)
    (h_closed : C.IsClosed) : Even C.length := by
  obtain ⟨B⟩ := hG
  cases C with
  | nil u => simp
  | cons u e W =>
  · simp only [cons_isClosed_iff, cons_isWalk_iff] at h_closed hC
    have h1 : B.Opp u W.first := by
      simpa [IsLink.walk] using B.opp_first_get_iff hC.1.walk_isWalk (n := 1) (by simp)
    have hlen := B.opp_first_get_iff hC.2 (n := W.length) le_rfl
    simp only [get_length, ← h_closed] at hlen
    rwa [cons_length, Nat.even_add_one, Nat.not_even_iff_odd, ← hlen, B.opp_comm]

/-- If there is vertex `r` such that adjacent vertices always have opposite-parity distance
to `r`, then `G` is bipartite. -/
lemma bipartite_of_forall_parity_adj_swap {r : α}
    (h : ∀ ⦃x y⦄, G.Adj x y → (Odd (G.dist r x) ↔ Even (G.dist r y))) : G.Bipartite := by
  refine ⟨⟨{x ∈ V(G) | Even (G.dist r x)}, {x ∈ V(G) | Odd (G.dist r x)}, ?_, ?_, ?_⟩⟩
  · exact subset_antisymm (by simp +contextual)
      fun _ _ ↦ by simpa [← and_or_left, Nat.even_or_odd]
  · simp +contextual [disjoint_left]
  rintro e he
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  obtain hrx | hrx := Nat.even_or_odd <| (G.dist r x)
  · exact ⟨x, ⟨hxy.left_mem, hrx⟩, y, ⟨hxy.right_mem, by rwa [h hxy.adj.symm]⟩, hxy⟩
  refine ⟨y, ⟨hxy.right_mem, by rwa [← h hxy.adj]⟩, x, ⟨hxy.left_mem, hrx⟩, hxy.symm⟩

lemma IsForest.bipartite {F : Graph α β} (hF : IsForest F) : F.Bipartite := by
  classical

  wlog hFt : F.IsTree with aux
  · exact bipartite_iff_forall_component.2 fun H hH ↦
      aux (hF.anti hH.le) ⟨hF.anti hH.le, hH.connected⟩
  have hlp := hF.loopless
  obtain ⟨r, hr⟩ := hFt.connected.nonempty
  apply bipartite_of_forall_parity_adj_swap (r := r)
  rintro x y ⟨e, hxy⟩
  rw [← Nat.odd_add]
  wlog hle : F.dist r x ≤ F.dist r y generalizing x y with aux
  · rw [add_comm]
    exact aux hxy.symm (not_le.1 hle).le
  obtain ⟨P, hP, hPfirst, hPlast⟩ :=
    (hFt.connected.connBetween hxy.left_mem hr).exists_isShortestPath
  have hPy : F.IsPath (WList.cons y e P) := by
    suffices y ∉ P by simpa [cons_isPath_iff, hP.isPath, hPfirst, hxy.symm]
    intro hyP
    subst hPfirst hPlast
    have hle' := (hP.isPath.suffix <| P.suffixFromVertex_isSuffix y).isWalk.dist_le_length
    rw [suffixFromVertex_first hyP, suffixFromVertex_last, Graph.dist_comm] at hle'
    have hne : P.suffixFromVertex y ≠ P := by
      refine fun heq ↦ hxy.symm.adj.ne ?_
      rw [← heq, suffixFromVertex_first hyP]
    have hlt := (P.suffixFromVertex_isSuffix y).isSublist.length_lt hne
    rw [Graph.dist_comm] at hle
    linarith [hP.length_eq_dist]
  have hPl : P.length + 1 = F.dist y P.last := by simpa using
    (hF.isShortestPath_of_isPath hPy).length_eq_dist
  rw [← hPlast, ← hPfirst, Graph.dist_comm, ← hP.length_eq_dist, Graph.dist_comm, ← hPl]
  simp

/-- A graph is bipartite if and only if all its cycles are even -/
lemma bipartite_iff_forall_cycle_even : G.Bipartite ↔ ∀ C, G.IsCyclicWalk C → Even C.length := by
  refine ⟨fun h C hC ↦ h.length_even_of_isWalk_isClosed hC.isWalk hC.isClosed, fun h ↦ ?_⟩
  wlog hG : G.Connected with aux
  · exact bipartite_iff_forall_component.2 <|
      fun H hH ↦ aux (fun C hC ↦ h C (hC.of_le hH.le)) hH.connected
  obtain ⟨T, hT, hTG⟩ := hG.exists_isTree_spanningSubgraph
  obtain ⟨B⟩ := hT.isForest.bipartite
  refine ⟨B.of_isSpanningSubgraph hTG fun x y e he hexy ↦ ?_⟩
  have hxT : x ∈ V(T) := (hTG.vertexSet_eq ▸ hexy.left_mem)
  have hyT : y ∈ V(T) := (hTG.vertexSet_eq ▸ hexy.right_mem)
  rw [B.opp_iff_odd_dist hT.connected hxT hyT]
  obtain ⟨P, hP, rfl, rfl⟩ := (hT.connected.connBetween hxT hyT).exists_isShortestPath
  specialize h (cons P.last e P) ?_
  · exact (hP.isPath.of_le hTG.le).cons_isCyclicWalk hexy <| mt hP.isPath.isWalk.edge_mem_of_mem he
  rwa [cons_length, Nat.even_add_one, Nat.not_even_iff_odd, hP.length_eq_dist] at h

/-- The obvious bipartition of a complete bipartite graph. -/
@[simps]
def CompleteBipartiteGraph.bipartition (m n : ℕ) : (CompleteBipartiteGraph m n).Bipartition where
  left := Sum.inl '' Set.Iio m
  right := Sum.inr '' Set.Iio n
  union_eq := by
    ext x
    cases x <;> simp [CompleteBipartiteGraph]
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    cases h
  forall_edge e he := by
    have he' : e.1 < m ∧ e.2 < n := by
      simpa [CompleteBipartiteGraph] using he
    exact ⟨Sum.inl e.1, by simp [he'.1], Sum.inr e.2, by simp [he'.2],
      by simp [CompleteBipartiteGraph, he']⟩

@[simp]
lemma completeBipartiteGraph_bipartite (m n : ℕ) : (CompleteBipartiteGraph m n).Bipartite :=
  ⟨CompleteBipartiteGraph.bipartition m n⟩


/-- A complete-bipartite graph with vertex set a sum type and edge set a product type. -/
@[simps]
def completeBipartiteGraphOn (A : Set α) (B : Set β) : Graph (α ⊕ β) (α × β) where
  vertexSet := .inl '' A ∪ .inr '' B
  edgeSet := A ×ˢ B
  IsLink e x y := (x = .inl e.1 ∧ e.1 ∈ A ∧ y = .inr e.2 ∧ e.2 ∈ B) ∨
    (y = .inl e.1 ∧ e.1 ∈ A ∧ x = .inr e.2 ∧ e.2 ∈ B)
  isLink_symm := by grind [Std.Symm]
  eq_or_eq_of_isLink_of_isLink := by grind
  edge_mem_iff_exists_isLink := by simp
  left_mem_of_isLink := by simp +contextual

variable {A : Set α} {B : Set β}

@[simp]
lemma completeBipartiteGraphOn_adj_inl_inr_iff {x y} :
    (completeBipartiteGraphOn A B).Adj (.inl x) (.inr y) ↔ x ∈ A ∧ y ∈ B := by
  simp [Graph.Adj]

@[simp]
lemma completeBipartiteGraphOn_adj_inr_inl_iff {x y} :
    (completeBipartiteGraphOn A B).Adj (.inr y) (.inl x) ↔ x ∈ A ∧ y ∈ B := by
  simp [Graph.Adj]

@[simp]
lemma completeBipartiteGraphOn_not_adj_inl_inl :
    ¬ (completeBipartiteGraphOn A B).Adj (.inl x) (.inl y) := by
  simp [Graph.Adj]

@[simp]
lemma completeBipartiteGraphOn_not_adj_inr_inr {x y} :
    ¬ (completeBipartiteGraphOn A B).Adj (.inr x) (.inr y) := by
  simp [Graph.Adj]

@[simp]
lemma completeBipartiteGraphOn_inc_iff {x : α ⊕ β} {e : α × β} :
    (completeBipartiteGraphOn A B).Inc e x ↔
      (e.1 ∈ A ∧ e.2 ∈ B) ∧ (x = .inl e.1 ∨ x = .inr e.2) := by
  simp only [Inc, completeBipartiteGraphOn_isLink, Sum.exists, reduceCtorEq, false_and, and_false,
    Sum.inl.injEq, false_or, exists_eq_left, Sum.inr.injEq, or_false, exists_and_left, ↓existsAndEq,
    true_and]
  tauto

@[simp]
instance completeBipartiteGraphOn_simple (A : Set α) (B : Set β) :
    (completeBipartiteGraphOn A B).Simple := by
  rw [simple_iff]
  simp only [loopless_iff, IsLoopAt, completeBipartiteGraphOn_isLink]
  simp +contextual

@[simp]
lemma completeBipartiteGraphOn_loopless (A : Set α) (B : Set β) :
    (completeBipartiteGraphOn A B).Loopless :=
  (completeBipartiteGraphOn_simple A B).1

lemma completeBipartiteGraphOn_map_swap (A : Set α) (B : Set β) :
    ((completeBipartiteGraphOn A B).map Sum.swap).edgeMap Prod.swap=
      completeBipartiteGraphOn B A
      :=
  Eq.symm <| eq_map_edgeMap_of_forall_inc Prod.swap_injective.injOn (by simp [Set.ext_iff])
    (by simp +contextual) (by simp +contextual)

lemma completeBipartiteGraphOn_eDegree_inl (hx : x ∈ A) :
    (completeBipartiteGraphOn A B).eDegree (.inl x) = B.encard := by
  rw [eDegree_eq_encard_adj, ← encard_preimage_of_injective_subset_range Sum.inr_injective]
  · simp [Neighbor, hx]
  simp [Neighbor, subset_def]

lemma completeBipartiteGraphOn_eDegree_inr {x : β} (hx : x ∈ B) :
    (completeBipartiteGraphOn A B).eDegree (.inr x) = A.encard := by
  rw [← completeBipartiteGraphOn_map_swap, eDegree_edgeMap _ _ Prod.swap_injective.injOn,
    show Sum.inr x = Sum.swap (.inl x) from rfl, eDegree_map_of_injective _ _ (by simp [Injective]),
    completeBipartiteGraphOn_eDegree_inl hx]

@[simp]
lemma completeBipartiteGraphOn_empty_left (B : Set β) :
    completeBipartiteGraphOn (∅ : Set α) B = noEdge (Sum.inr '' B) (α × β) := by
  ext <;> simp

@[simp]
lemma completeBipartiteGraphOn_empty_right (A : Set α) :
    completeBipartiteGraphOn A (∅ : Set β) = noEdge (Sum.inl '' A) (α × β) := by
  ext <;> simp

lemma completeBipartiteGraphOn_preconnected_iff :
    (completeBipartiteGraphOn A B).Preconnected ↔
      ((A = ∅ → B.Subsingleton) ∧ (B = ∅ → A.Subsingleton)) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [Sum.inr_injective.injOn.subsingleton_image_iff]
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp [Sum.inl_injective.injOn.subsingleton_image_iff]
  simp only [hA.ne_empty, IsEmpty.forall_iff, hB.ne_empty, and_self, iff_true]
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine (connected_of_vertex (u := Sum.inl a) (by simpa) ?_).pre
  rintro (y | y) hy
  · exact (Adj.connBetween (y := .inr b) (by simpa [hb] using hy)).trans <|
      Adj.connBetween <| by simp [ha, hb]
  exact Adj.connBetween (by simpa [ha] using hy)

lemma completeBipartiteGraphOn_connected (hA : A.Nonempty) (hB : B.Nonempty) :
    (completeBipartiteGraphOn A B).Connected := by
  simp [connected_iff, hA, completeBipartiteGraphOn_preconnected_iff, hA.ne_empty, hB.ne_empty]

lemma completeBipartiteGraphOn_deleteVerts (A : Set α) (B : Set β) (X : Set (α ⊕ β)) :
    (completeBipartiteGraphOn A B) - X =
    completeBipartiteGraphOn (A \ (.inl ⁻¹' X)) (B \ .inr ⁻¹' X) := by
  refine ext_inc ?_ ?_
  · ext x
    cases x with simp
  rintro e (x | x)
  · simp only [deleteVerts_inc_iff, completeBipartiteGraphOn_inc_iff, Sum.inl.injEq, reduceCtorEq,
    or_false, mem_setIncEdges_iff, Sum.exists, exists_eq_right_right, Sum.inr.injEq, false_or,
    not_or, not_and, mem_sdiff, mem_preimage]
    grind
  simp only [deleteVerts_inc_iff, completeBipartiteGraphOn_inc_iff, reduceCtorEq, Sum.inr.injEq,
    false_or, mem_setIncEdges_iff, Sum.exists, Sum.inl.injEq, or_false, exists_eq_right_right,
    not_or, not_and, mem_sdiff, mem_preimage]
  grind

lemma completeBipartiteGraphOn_sdiff_left (A X : Set α) (B : Set β) :
    (completeBipartiteGraphOn (A \ X) B) = (completeBipartiteGraphOn A B) - (.inl '' X) := by
  simp [completeBipartiteGraphOn_deleteVerts, Sum.inl_injective]

lemma completeBipartiteGraphOn_sdiff_right (A : Set α) (B X : Set β) :
    (completeBipartiteGraphOn A (B \ X)) = (completeBipartiteGraphOn A B) - (.inr '' X) := by
  simp [completeBipartiteGraphOn_deleteVerts, Sum.inr_injective]

lemma completeBipartiteGraphOn_mono_left {A' : Set α} (hA' : A' ⊆ A) (B : Set α) :
    completeBipartiteGraphOn A' B ≤i completeBipartiteGraphOn A B := by
  rw [← sdiff_sdiff_cancel_left hA', completeBipartiteGraphOn_sdiff_left]
  exact deleteVerts_isInducedSubgraph ..

lemma completeBipartiteGraphOn_mono_right {B' : Set β} (A : Set α) (hB' : B' ⊆ B) :
    completeBipartiteGraphOn A B' ≤i completeBipartiteGraphOn A B := by
  rw [← sdiff_sdiff_cancel_left hB', completeBipartiteGraphOn_sdiff_right]
  exact deleteVerts_isInducedSubgraph ..
