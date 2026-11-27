module

public import Matroid.GraphTheory.Graph.Finite

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Finite.List
import Matroid.ForMathlib.Tactic.ENatToNat

-- This file contains all relevant lemmas on walks/paths/cycles.
-- All three are included together for convenience.

public section

open WList Set

namespace Graph

variable {α β ι : Type*} {x y z u v a b : α} {e f : β} {G H : Graph α β} {w p q P Q C : WList α β}
         {m n : ℕ}

lemma IsTrail.length_le_ncard [G.Finite] (hp : G.IsTrail p) : p.length ≤ E(G).ncard := by
  have := hp.length_le_encard
  rw [← G.edgeSet_finite.cast_ncard_eq] at this
  norm_cast at this

----- PathSet

def PathSet (G : Graph α β) := {p | IsPath G p}

lemma pathSet_finite (G : Graph α β) [G.Finite] : G.PathSet.Finite := by
  let f : G.PathSet →
    {l : List V(G) // l.length ≤ V(G).ncard} × {l : List E(G) // l.length ≤ E(G).ncard} := fun P ↦
    (⟨P.prop.isWalk.vertexAttach, by
      simp only [IsWalk.vertexAttach_length, length_vertex]
      exact P.prop.length_le_ncard⟩,
    ⟨P.prop.isWalk.edgeAttach, by
      rw [IsWalk.edgeAttach_length]
      exact P.prop.isTrail.length_le_ncard⟩)
  have f_inj : Function.Injective f := by
    intro ⟨P, hp⟩ ⟨Q, hq⟩ heq
    simp only [PathSet, mem_ofPred_eq] at hp hq
    obtain ⟨hV, hE⟩ := by
      simpa [Prod.mk.injEq, Subtype.mk.injEq, f, IsWalk.vertexAttach, IsWalk.edgeAttach] using heq
    apply_fun List.unattach at hV hE
    replace hV := List.unattach_attachWith ..|>.symm.trans hV |>.trans (List.unattach_attachWith ..)
    replace hE := List.unattach_attachWith ..|>.symm.trans hE |>.trans (List.unattach_attachWith ..)
    ext1
    exact ext_vertex_edge hV hE
  have : Finite {l : List V(G) // l.length ≤ V(G).ncard} :=
    @List.finite_length_le _ G.vertexSet_finite _
  have : Finite {l : List E(G) // l.length ≤ E(G).ncard} :=
    @List.finite_length_le _ G.edgeSet_finite _
  exact Finite.of_injective f f_inj

lemma pathSet_nonempty (G : Graph α β) (hnonempty : V(G).Nonempty) : G.PathSet.Nonempty := by
  obtain ⟨x, hx⟩ := hnonempty
  use nil x
  simpa [PathSet]

--------- IsLongestPath

@[expose]
def IsLongestPath (G : Graph α β) (p : WList (α) β) :=
  MaximalFor G.IsPath (fun w => w.length) p

@[simp]
lemma IsLongestPath.isPath {p} (h : G.IsLongestPath p) : G.IsPath p := h.1

lemma exists_longest_path [G.Finite] (hNeBot : V(G).Nonempty) :
    ∃ p, G.IsLongestPath p :=
  G.pathSet_finite.exists_maximalFor _ _ (G.pathSet_nonempty hNeBot)

@[simp]
lemma IsLongestPath.reverse (hp : G.IsLongestPath p) : G.IsLongestPath p.reverse := by
  simp only [IsLongestPath, MaximalFor, reverse_isPath_iff, reverse_length]
  exact hp

-- TODO: this already exists in library.
-- by maximality, each neighbour of is on the path
lemma first_neighbors_mem_path (hP : G.IsLongestPath P) (hx : G.Adj P.first x) : x ∈ P := by
  by_contra hyp
  obtain ⟨e, he⟩ := hx
  have hQ : G.IsPath (cons x e P) := by simp_all [he.symm]
  simpa using hP.le hQ

-- similarly, the same statement but reverse in direction
lemma last_neighbors_mem_path (hP : G.IsLongestPath P) (hx : G.Adj P.last x) :x ∈ P := by
  simpa using first_neighbors_mem_path hP.reverse (by simpa)

-- lemma rotate_pre_suf [DecidableEq α] (w : WList α β) {a : ℕ} :
--     (w.rotate a).suffixFromVertex (w.get a) = w.suffixFromVertex (w.get a) := by sorry

-- lemma IsCycle.rotate_pre_suff [DecidableEq α] {C : WList α β} (hC : G.IsCycle C) {a : ℕ }
--   (hnt : C.Nonempty) (hla : a ≤ C.length) (ha : 1 ≤ a ) :
--   (C.rotate a).prefixUntilVertex (C.last ) = C.suffixFromVertex (C.get a) := by
-- induction a with
-- | zero =>
-- simp
-- by_contra
-- exact Nat.not_succ_le_zero 0 ha
-- | succ n IH =>
-- have hwnt : (C.rotate n).Nonempty := by sorry
-- rw[←rotate_rotate C n 1] --SuffixFromVertex_get C hnt hla hw ]
-- -- obtain ⟨e, hC ⟩ := rotate_one hwnt
-- -- rw[hC]
-- -- set w' := (w.rotate n) with h_w'
-- -- have : ((w.rotate n).tail.concat e (w.rotate n).tail.first).prefixUntilVertex w.last
-- --     = ((w.rotate n).prefixUntilVertex w.last).tail := by
-- --   rw[←h_w']
-- --   have hlin : w.last ∈ w'.tail := by sorry
-- --   rw[prefixUntilVertex_concat_of_exists w'.tail hlin, prefixUntilVertex_tail w']
-- --   rw[h_w']
-- --   sorry
-- --   sorry
-- --   exact hwnd
-- sorry
