module

public import Matroid.GraphTheory.HypergraphLike.Finite
public import Matroid.GraphTheory.HypergraphLike.Subgraph
public import Matroid.GraphTheory.HypergraphLike.Hierarchy.Directed
public import Matroid.ForMathlib.Data.Set.Compactness

@[expose] public section

open Set
open scoped Filter

namespace HypergraphLike

variable {ι V I E Gr Gr₂ : Type*} {G : Gr} {H : Gr₂} [HypergraphLike V I E G]
  [HypergraphLike V I E H] {S T : Set V} {B F : Set E} {e : E} {u v : V}

def edgeCut (G : Gr) [HypergraphLike V I E G] (S : Set V) : Set E :=
  {e | (incVerts G e ∩ S).Nonempty ∧ (incVerts G e \ S).Nonempty}

scoped notation "δ(" G ", " S ")" => edgeCut G S

def IsEdgeCut (G : Gr) [HypergraphLike V I E G] (F : Set E) : Prop :=
  ∃ S : Set V, δ(G, S) = F

def IsBond (G : Gr) [HypergraphLike V I E G] (F : Set E) : Prop :=
  Minimal (fun F ↦ IsEdgeCut G F ∧ F.Nonempty) F

@[simp]
lemma mem_edgeCut : e ∈ δ(G, S) ↔ (incVerts G e ∩ S).Nonempty ∧ (incVerts G e \ S).Nonempty :=
  Iff.rfl

lemma edgeCut_subset (G : Gr) [HypergraphLike V I E G] (S : Set V) : δ(G, S) ⊆ E(G) :=
  fun _ ⟨⟨_, hv, _⟩, _⟩ ↦ mem_edges_of_mem_incVerts hv

lemma edgeCut_congr (h : ∀ v ∈ V(G), v ∈ S ↔ v ∈ T) : δ(G, S) = δ(G, T) := by
  ext e
  have hST (v) (hv : v ∈ incVerts G e) := h v (incVerts_subset_verts hv)
  simp only [mem_edgeCut, Set.Nonempty, mem_inter_iff, mem_sdiff]
  grind

@[simp]
lemma edgeCut_inter_verts (G : Gr) [HypergraphLike V I E G] (S : Set V) :
    δ(G, S ∩ V(G)) = δ(G, S) :=
  edgeCut_congr fun _ hv ↦ by simp [hv]

@[simp]
lemma edgeCut_compl (G : Gr) [HypergraphLike V I E G] (S : Set V) : δ(G, Sᶜ) = δ(G, S) := by
  ext e
  simp only [mem_edgeCut, Set.Nonempty, mem_inter_iff, mem_sdiff, mem_compl_iff, not_not]
  exact and_comm

@[simp]
lemma edgeCut_verts_sdiff (G : Gr) [HypergraphLike V I E G] (S : Set V) :
    δ(G, V(G) \ S) = δ(G, S) := by
  rw [sdiff_eq_compl_inter, edgeCut_inter_verts, edgeCut_compl]

@[simp]
lemma edgeCut_empty (G : Gr) [HypergraphLike V I E G] : δ(G, (∅ : Set V)) = ∅ := by
  ext e
  simp

@[simp]
lemma edgeCut_univ (G : Gr) [HypergraphLike V I E G] : δ(G, (univ : Set V)) = ∅ := by
  ext e
  simp

@[simp]
lemma edgeCut_verts (G : Gr) [HypergraphLike V I E G] : δ(G, V(G)) = ∅ := by
  simpa using edgeCut_inter_verts G (univ : Set V)

lemma notMem_edgeCut_of_subsingleton (h : (incVerts G e).Subsingleton) : e ∉ δ(G, S) := by
  rintro ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
  exact hvS (h hu hv ▸ huS)

lemma mem_edgeCut_iff_isLink [Undirected G] : e ∈ δ(G, S) ↔ ∃ u ∈ S, ∃ v ∉ S, IsLink G e u v :=
  ⟨fun ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩ ↦ ⟨u, huS, v, hvS,
    (isLink_iff_mem_incVerts (show u ≠ v from fun h ↦ hvS (h ▸ huS))).mpr ⟨hu, hv⟩⟩,
    fun ⟨u, huS, v, hvS, h⟩ ↦ ⟨⟨u, h.left_mem_incVerts, huS⟩, ⟨v, h.right_mem_incVerts, hvS⟩⟩⟩

lemma eventually_mem_edgeCut_of_mem_edgeCut_setOf_eventually {p : Ultrafilter ι} {s : ι → Set V}
    (he : e ∈ δ(G, {v | ∀ᶠ i in p, v ∈ s i})) : ∀ᶠ i in p, e ∈ δ(G, s i) := by
  obtain ⟨⟨u, hu, hus⟩, ⟨v, hv, hvs⟩⟩ := he
  exact (hus.and (p.eventually_not.mpr hvs)).mono fun i hi ↦ ⟨⟨u, hu, hi.1⟩, ⟨v, hv, hi.2⟩⟩

lemma mem_edgeCut_setOf_eventually_iff (p : Ultrafilter ι) (s : ι → Set V)
    (hfin : (incVerts G e).Finite := by exact Set.toFinite _) :
    e ∈ δ(G, {v | ∀ᶠ i in p, v ∈ s i}) ↔ ∀ᶠ i in p, e ∈ δ(G, s i) := by
  simp only [mem_edgeCut, Set.Nonempty, mem_inter_iff, mem_ofPred_eq, mem_sdiff,
    Filter.eventually_and, Ultrafilter.eventually_exists_mem_iff hfin, p.eventually_not]

lemma edgeCut_setOf_eventually [FiniteIncVerts G] (p : Ultrafilter ι) (s : ι → Set V) :
    δ(G, {v | ∀ᶠ i in p, v ∈ s i}) = {e | ∀ᶠ i in p, e ∈ δ(G, s i)} :=
  Set.ext fun _ ↦ mem_edgeCut_setOf_eventually_iff p s

lemma IsSubgraph.edgeCut_subset (hHG : IsSubgraph H G) : δ(H, S) ⊆ δ(G, S) :=
  fun _ ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩ ↦
    ⟨⟨u, hHG.incVerts_mono hu, huS⟩, ⟨v, hHG.incVerts_mono hv, hvS⟩⟩

lemma IsSubgraph.edgeCut_eq_inter (hHG : IsSubgraph H G)
    (h : ∀ e ∈ E(H), incVerts H e = incVerts G e) : δ(H, S) = E(H) ∩ δ(G, S) := by
  ext e
  exact ⟨fun he ↦ ⟨HypergraphLike.edgeCut_subset H S he, hHG.edgeCut_subset he⟩,
    fun ⟨he, heS⟩ ↦ by simpa only [mem_edgeCut, h e he] using heS⟩

lemma isEdgeCut_edgeCut (G : Gr) [HypergraphLike V I E G] (S : Set V) : IsEdgeCut G δ(G, S) :=
  ⟨S, rfl⟩

@[simp]
lemma isEdgeCut_empty (G : Gr) [HypergraphLike V I E G] : IsEdgeCut G ∅ :=
  ⟨∅, edgeCut_empty G⟩

lemma IsEdgeCut.subset (hF : IsEdgeCut G F) : F ⊆ E(G) := by
  obtain ⟨S, rfl⟩ := hF
  exact edgeCut_subset G S

lemma isEdgeCut_iff_exists_subset : IsEdgeCut G F ↔ ∃ S ⊆ V(G), δ(G, S) = F := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S ∩ V(G), inter_subset_right, ?_⟩, fun ⟨S, _, hS⟩ ↦ ⟨S, hS⟩⟩
  rwa [edgeCut_inter_verts]

lemma IsEdgeCut.of_isSubgraph (hF : IsEdgeCut G F) (hHG : IsSubgraph H G)
    (h : ∀ e ∈ E(H), incVerts H e = incVerts G e) : IsEdgeCut H (E(H) ∩ F) := by
  obtain ⟨S, rfl⟩ := hF
  exact ⟨S, hHG.edgeCut_eq_inter h⟩

lemma IsEdgeCut.sInter_of_directedOn {C : Set (Set E)} (hC : C ⊆ {F | IsEdgeCut G F})
    (hd : DirectedOn (· ⊇ ·) C) (hne : C.Nonempty)
    (hfin : ∀ e ∈ ⋂₀ C, (incVerts G e).Finite := by exact fun e _ ↦ Set.toFinite _) :
    IsEdgeCut G (⋂₀ C) := by
  refine Set.sInter_mem_range hC hd hne fun e p he ↦ ?_
  by_cases hmem : e ∈ ⋂₀ C
  · have hev : ∀ᶠ S in p, e ∈ δ(G, S) := by simpa only [hmem, iff_true] using he
    exact iff_of_true ((mem_edgeCut_setOf_eventually_iff p id (hfin e hmem)).mpr hev) hmem
  refine iff_of_false (fun h ↦ ?_) hmem
  have hev := eventually_mem_edgeCut_of_mem_edgeCut_setOf_eventually h
  obtain ⟨S, hS, hiff⟩ := (hev.and he).exists
  exact hmem (hiff.mp hS)

lemma IsEdgeCut.iInter_of_antitone [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {A : ι → Set E}
    (hA : ∀ i, IsEdgeCut G (A i)) (hanti : Antitone A)
    (hfin : ∀ e ∈ ⋂ i, A i, (incVerts G e).Finite := by exact fun e _ ↦ Set.toFinite _) :
    IsEdgeCut G (⋂ i, A i) := by
  rw [← sInter_range] at hfin ⊢
  exact IsEdgeCut.sInter_of_directedOn (range_subset_iff.mpr hA) hanti.directed_ge.directedOn_range
    (range_nonempty A) hfin

lemma IsBond.isEdgeCut (hB : IsBond G B) : IsEdgeCut G B := hB.prop.1

lemma IsBond.nonempty (hB : IsBond G B) : B.Nonempty := hB.prop.2

lemma IsBond.subset (hB : IsBond G B) : B ⊆ E(G) := hB.isEdgeCut.subset

lemma IsBond.eq_of_subset (hB : IsBond G B) (hF : IsEdgeCut G F) (hne : F.Nonempty)
    (hFB : F ⊆ B) : F = B := Minimal.eq_of_subset hB ⟨hF, hne⟩ hFB

lemma IsEdgeCut.exists_isBond_of_finite (hF : IsEdgeCut G F) (hfin : F.Finite)
    (hne : F.Nonempty) : ∃ B ⊆ F, IsBond G B :=
  hfin.exists_minimal_subset (P := fun B ↦ IsEdgeCut G B ∧ B.Nonempty) ⟨hF, hne⟩

end HypergraphLike
