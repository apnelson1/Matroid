module

public import Mathlib.Analysis.Normed.Module.Basic
public import Matroid.MiniTauCeti.JCT.Geometry.SegmentFigure.Basic
public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink

import Matroid.MiniTauCeti.JCT.Geometry.PolygonalPath.Approximation
import Matroid.MiniTauCeti.JCT.Geometry.PolygonalPath.SegmentFigure
import Matroid.MiniTauCeti.JCT.Topology.Circuit.CompactParametrization
import Matroid.MiniTauCeti.JCT.Topology.ConnectedComponent

/-!
# Accessibility from arc nonseparation

A separating compact circuit in a real normed vector space is accessible in every
relative neighborhood from each component of its complement, provided embedded arcs do not
separate the ambient space.
-/

@[expose] public section

open Set Topology TopologicalSpace Function unitInterval

/-- Arc nonseparation makes every relative neighborhood of a separating compact circuit
accessible from each complementary component by a polygonal primitive link. -/
theorem IsCircuit.accessibility_of_arc_complements
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC : IsCircuit C) (hcompact : IsCompact C) (hsep : ¬ IsPreconnected Cᶜ)
    (harc : ∀ {A : Set X} {a b : X}, IsPrimitiveLink A a b → a ≠ b →
      IsPathConnected Aᶜ) {O : Set X} {p : X}
    (hO : IsOpen O) (hOC : (O ∩ C).Nonempty) (hp : p ∉ C) :
    ∃ q ∈ O ∩ C, ∃ L : Set X, IsPrimitiveLink L p q ∧ IsSegmentFigure L ∧
      L \ {q} ⊆ connectedComponentIn Cᶜ p := by
  let : SeparableSpace C := hcompact.isSeparable.separableSpace
  obtain ⟨x, hxO, hxC⟩ := hOC
  obtain ⟨P, hP, hPC⟩ := hC.exists_isSimpleLoop hcompact hxC
  obtain ⟨a, b, ha, hab, hb, hsmall⟩ := P.exists_subpath_compl_subset hO hxO hxO
  have hne : P a ≠ P b := fun heq ↦ hab.ne (hP ⟨ha.le, hab.trans hb⟩ ⟨(ha.trans hab).le, hb⟩ heq)
  have hlink := IsPrimitiveLink.of_injective (hP.isPrimitive.injective_subpath hne)
  have hsub : range (P.subpath a b) ⊆ C := by
    rw [← hPC, P.range_subpath_of_le a b hab.le]
    exact image_subset_range ..
  obtain ⟨r, hr, hpr⟩ := exists_connectedComponentIn_ne hsep p
  have hconn := harc hlink hne
  obtain ⟨Q, hQB⟩ := (hconn.joinedIn p (fun hz ↦ hp (hsub hz))
    r (fun hz ↦ hr (hsub hz))).exists_polygonalPath_of_open hlink.isClosed.isOpen_compl
  have hmeet : (Q.toSet ∩ C).Nonempty := by
    by_contra! hempty
    have hQC : Q.toSet ⊆ Cᶜ := by
      intro z hz hzC
      have : z ∈ (∅ : Set X) := hempty ▸ ⟨hz, hzC⟩
      exact this.elim
    have hrcomp := Q.isConnected_toSet.isPreconnected.subset_connectedComponentIn
      (Q.mem_toSet_of_mem_vertices Q.first_mem_vertices) hQC
      (Q.mem_toSet_of_mem_vertices Q.last_mem_vertices)
    exact hpr (connectedComponentIn_eq hrcomp)
  obtain ⟨q, ⟨hqQ, hqC⟩, L, hL, hpoly, -, hbefore⟩ :=
    Q.exists_primitiveLink_first_contact hcompact.isClosed hp hmeet
  refine ⟨q, ⟨?_, hqC⟩, L, hL, hpoly, hbefore⟩
  apply hsmall
  exact ⟨hPC.symm ▸ hqC, hQB hqQ⟩
