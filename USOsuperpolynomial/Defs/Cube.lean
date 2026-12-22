module

public import Mathlib

/-!
# Cubes, orientations, unique sink orientations
(paper: Section 1, and Section 2 (`sec:preliminaries`))

## Conventions

* Coordinates are the elements of a type `ι` with decidable equality. A vertex of
  the cube is a function `ι → Bool`; the `n`-cube is the case `ι = Fin n`.
* An orientation is given by its *outmap* `s`: `s x i = true` means that the
  `i`-edge at the vertex `x` is outgoing at `x`. `IsOrientation` says that every
  edge is outgoing at exactly one of its two endpoints.
* The face `F(D, v)` of the paper is the predicate `InFace D v`: the coordinates
  in `D` are fixed to their values in `v`, all others are free. `D = ∅` gives the
  whole cube.
-/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

/-- A vertex of the cube `Q_ι`: one bit per coordinate (paper: `{0,1}^I`). -/
abbrev Vertex (ι : Type*) := ι → Bool

/-- The neighbour of `x` across its `i`-edge (the paper's "`i`-edge at `x`" joins
`x` and `flip x i`). -/
def flip (x : Vertex ι) (i : ι) : Vertex ι := Function.update x i (!x i)

/-- `InFace D v x` says `x ∈ F(D, v) = {x : x_i = v_i for every i ∈ D}`
(paper: Section 2, display). -/
def InFace (D : Finset ι) (v x : Vertex ι) : Prop := ∀ i ∈ D, x i = v i

instance (D : Finset ι) (v x : Vertex ι) : Decidable (InFace D v x) :=
  inferInstanceAs (Decidable (∀ i ∈ D, x i = v i))

/-- An outmap: `s x i = true` iff the `i`-edge at `x` is outgoing at `x`.
`s x` is exactly the answer to a query at `x` (paper: Section 2). -/
abbrev Outmap (ι : Type*) := Vertex ι → ι → Bool

/-- The outmap is an orientation of the cube: each edge is outgoing at exactly
one endpoint. -/
def IsOrientation (s : Outmap ι) : Prop := ∀ x i, s (flip x i) i = !s x i

/-- `outdeg s x` is the number of outgoing edges at `x` (paper: `deg⁺(x)`). -/
def outdeg [Fintype ι] (s : Outmap ι) (x : Vertex ι) : ℕ :=
  (Finset.univ.filter fun i => s x i = true).card

/-- `x` is a sink: it has no outgoing edge. -/
def IsSink (s : Outmap ι) (x : Vertex ι) : Prop := ∀ i, s x i = false

/-- Unique sink orientation (paper: Sections 1 and 2): an orientation in which every
face `F(D, v)` has exactly one vertex with no outgoing edge inside that face
(the edges inside the face are those in coordinates `i ∉ D`). -/
def IsUSO (s : Outmap ι) : Prop :=
  IsOrientation s ∧ ∀ (D : Finset ι) (v : Vertex ι),
    ∃! x, InFace D v x ∧ ∀ i, i ∉ D → s x i = false

/-- One directed edge `x → y` of the orientation. -/
def Step (s : Outmap ι) (x y : Vertex ι) : Prop := ∃ i, s x i = true ∧ y = flip x i

/-- The orientation is acyclic: no directed cycle (paper: Sections 1 and 2). -/
def IsAcyclic (s : Outmap ι) : Prop := ∀ x, ¬ Relation.TransGen (Step s) x x

end USOsuperpolynomial
