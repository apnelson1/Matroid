module

public import Mathlib.Basic.Finite.Defs
public import Matroid.GraphTheory.HypergraphLike.Basic

import Mathlib.Data.Set.Finite.Basic

/-!
# Finite hypergraph-like objects

Finiteness concerns the vertices, incidences, and edges of the object, independently of its
ambient label types. Repeated incidences and edges with no incidences are counted separately.
-/

@[expose] public section

namespace HypergraphLike

variable {V ι E Gr : Type*} {G : Gr} [HypergraphLike V ι E G]

/-- A hypergraph-like object is finite when its vertex, incidence, and edge sets are finite. -/
protected class Finite (G : Gr) [HypergraphLike V ι E G] : Prop where
  vertexSet_finite : V(G).Finite
  incidenceSet_finite : I(G).Finite
  edgeSet_finite : E(G).Finite

abbrev FiniteVertexFibers (G : Gr) [HypergraphLike V ι E G] := ∀ v : V, Finite (vertexFiber G v)

abbrev FiniteEdgeFibers (G : Gr) [HypergraphLike V ι E G] := ∀ e : E, Finite (edgeFiber G e)

abbrev FiniteIncVerts (G : Gr) [HypergraphLike V ι E G] := ∀ e : E, Finite (incVerts G e)

abbrev FiniteIncEdges (G : Gr) [HypergraphLike V ι E G] := ∀ v : V, Finite (incEdges G v)

protected class LocallyFinite (G : Gr) [HypergraphLike V ι E G] : Prop where
  vertexFinite (v : V) : Finite (vertexFiber G v)
  edgeFinite (e : E) : Finite (edgeFiber G e)

attribute [instance] LocallyFinite.vertexFinite LocallyFinite.edgeFinite

lemma LocallyFinite.of_finite_fibers [FiniteVertexFibers G] [FiniteEdgeFibers G] :
    HypergraphLike.LocallyFinite G where
  vertexFinite _ := inferInstance
  edgeFinite _ := inferInstance

instance [HypergraphLike.Finite G] : Finite V(G) := Finite.vertexSet_finite

instance [HypergraphLike.Finite G] : Finite I(G) := Finite.incidenceSet_finite

instance [HypergraphLike.Finite G] : Finite E(G) := Finite.edgeSet_finite

instance [Finite I(G)] (e : E) : Finite (edgeFiber G e) :=
  ((Set.toFinite I(G)).subset edgeFiber_subset_incs).to_subtype

instance [Finite I(G)] (v : V) : Finite (vertexFiber G v) :=
  ((Set.toFinite I(G)).subset vertexFiber_subset_incs).to_subtype

instance [Finite I(G)] : HypergraphLike.LocallyFinite G :=
  LocallyFinite.of_finite_fibers

instance (e : E) [Finite (edgeFiber G e)] : Finite (incVerts G e) :=
  (((Set.toFinite (edgeFiber G e)).of_finite_image Subtype.val_injective.injOn).image
    (fun i : I(G) ↦ (attach' i : V))).to_subtype

instance (v : V) [Finite (vertexFiber G v)] : Finite (incEdges G v) :=
  (((Set.toFinite (vertexFiber G v)).of_finite_image Subtype.val_injective.injOn).image
    (fun i : I(G) ↦ (edgeMap' i : E))).to_subtype

instance [Finite V(G)] (e : E) : Finite (incVerts G e) :=
  ((Set.toFinite V(G)).subset incVerts_subset_verts).to_subtype

instance [Finite E(G)] (v : V) : Finite (incEdges G v) :=
  ((Set.toFinite E(G)).subset incEdges_subset_edges).to_subtype

end HypergraphLike
