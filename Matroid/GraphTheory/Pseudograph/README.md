# Pseudographs

[Basic.lean](Basic.lean) defines `Pseudograph` on ambient vertex, incidence, and edge types.
Only incidences in `I(P)` belong to the graph. Each edge has two paired incidences, including loops.

[ToGraph.lean](ToGraph.lean) develops the coarse graph, incidence and morphism API, and the
quotient by incidence relabelling.

- `Pseudograph.toGraph` forgets incidence labels. Its fibres are the incidence-equivalence
  classes. `Pseudograph.toGraph_isLink_iff` describes links in the coarse graph.
- [HypergraphLike.Orientation](../HypergraphLike/Orientation.lean) supplies orientations.
  `HypergraphLike.Orientation.isLink_source_target` relates the chosen endpoints to the coarse graph.
- `HypergraphLike.Hom.toGraphHom` forgets incidence labels in a homomorphism.
- `Pseudograph.Equiv` describes incidence relabellings. The quotient equivalence is
  `Pseudograph.quotientGraphEquivCurrentGraph`.
- `Pseudograph.ofGraph` chooses a presentation of a graph. `Pseudograph.ofGraphIsoEmbedding`
  lifts graph embeddings between chosen presentations. The lifted incidence map flips the
  Boolean coordinate when the chosen endpoint orderings disagree. A subgraph inclusion uses
  `Graph.Emb.ofLe`.

The half-edge realization uses one half-interval for each member of `I(P)` and retains isolated
vertices. Unused ambient incidence labels contribute no points. Incidence relabelling compares
`I(P)` and `I(Q)` without a requirement on unused ambient labels.

The morphisms are `HypergraphLike.Hom`, `HypergraphLike.Emb`, and `HypergraphLike.Iso`.
Incidence relabellings use `Pseudograph.Equiv.toIso` and the shared realization maps directly.
`HypergraphLike.Finite P` means that `V(P)`, `I(P)`, and `E(P)` are finite. The ambient label
types may be infinite. The [shared graph morphism API](../HypergraphLike/Graph/Hom.lean) proves
pairing preservation. An `IncHom` can collapse the two incidences of an edge.
`Pseudograph.Embedding` fixes vertex and edge labels while allowing incidence relabelling.
`HypergraphLike.IsSubgraph` also preserves the incidence labels.

The realization theory studies separation, open-edge homeomorphisms, path components, induced
continuous maps, closed embeddings, homeomorphisms, and compactness for finite pseudographs.
Related graph constructions include connectedness bridges, CW structure, metrics, and drawing
maps. The identity from the quotient topology to the unit-edge metric topology is continuous.
