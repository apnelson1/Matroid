module

public import Matroid.MiniTauCeti.JCT.Topology.PrimitiveLink

@[expose] public section

open Set Function TopologicalSpace Set.Notation

variable {X : Type*} [TopologicalSpace X]

structure GraphLike (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  vertexSet : Set X
  t2Space : T2Space carrier
  subset : vertexSet ⊆ carrier
  isClosed : IsClosed (carrier ↓∩ vertexSet)
  isTotallySeparated : IsTotallySeparated (carrier ↓∩ vertexSet)
  interior_isOpen' (p : X) (hp : p ∈ carrier \ vertexSet) :
    IsOpen (carrier ↓∩ connectedComponentIn (carrier \ vertexSet) p)
  exists_IsPrimitiveLink' (p : X) (hp : p ∈ carrier \ vertexSet) :
    let U := connectedComponentIn (carrier \ vertexSet) p
    ∃ x y : vertexSet, (carrier ∩ closure U) \ U = {x.1, y.1} ∧
      IsPrimitiveLink (carrier ∩ closure U) x.1 y.1

initialize_simps_projections GraphLike (as_prefix carrier, carrier → coe)

attribute [instance] GraphLike.t2Space

def IsGraphLike (S : Set X) : Prop := ∃ G : GraphLike X, G.carrier = S

variable {G : GraphLike X}

namespace GraphLike

instance : CoeTC (GraphLike X) (Set X) := ⟨GraphLike.carrier⟩

instance : Membership X (GraphLike X) := ⟨fun G x ↦ x ∈ (G : Set X)⟩

instance : CoeSort (GraphLike X) (Type _) := ⟨fun G ↦ {x : X // x ∈ G}⟩

scoped notation "V(" G ")" => GraphLike.vertexSet G

def edgeSet (G : GraphLike X) : Set (Set X) :=
  {e | ∃ p ∈ G.carrier \ V(G), G.carrier ∩ closure (connectedComponentIn (G.carrier \ V(G)) p) = e}

scoped notation "E(" G ")" => GraphLike.edgeSet G

def edgeInterior (G : GraphLike X) (e : Set X) : Set X := e \ V(G)

def edgeBoundary (G : GraphLike X) (e : Set X) : Set X := e ∩ V(G)

def IsLink (G : GraphLike X) (e : Set X) (x y : X) : Prop :=
  e ∈ E(G) ∧ G.edgeBoundary e = {x, y}

protected class Finite (G : GraphLike X) : Prop where
  vertexSet_finite : G.vertexSet.Finite
  edgeSet_finite : E(G).Finite

instance (G : GraphLike X) [G.Finite] : _root_.Finite G.vertexSet :=
  Finite.vertexSet_finite.to_subtype

instance (G : GraphLike X) [G.Finite] : _root_.Finite E(G) :=
  Finite.edgeSet_finite.to_subtype

structure finer (G H : GraphLike X) : Prop where
  carrier_eq : G.carrier = H.carrier
  vertices_subset : G.vertexSet ⊆ H.vertexSet

def faceSet (G : GraphLike X) : Set (Set X) :=
  {F | ∃ x ∈ G.carrierᶜ, connectedComponentIn G.carrierᶜ x = F}

scoped notation "F(" G ")" => GraphLike.faceSet G

noncomputable def faceAt (G : GraphLike X) (x : X) : Set X :=
  connectedComponentIn G.carrierᶜ x

def FaceBoundaryComponent (F : Set X) := ConnectedComponents ↥(frontier F)

def FaceInc (G : GraphLike X) (v : X) (F : Set X) : Prop :=
  F ∈ F(G) ∧ v ∈ V(G) ∧ v ∈ frontier F

def IsBoundaryEdge (G : GraphLike X) (e F : Set X) : Prop :=
  F ∈ F(G) ∧ e ∈ E(G) ∧ (G.edgeInterior e ∩ frontier F).Nonempty

def boundingFaces (G : GraphLike X) (x : X) : Set (Set X) :=
  {F | F ∈ F(G) ∧ x ∈ frontier F}

end GraphLike
