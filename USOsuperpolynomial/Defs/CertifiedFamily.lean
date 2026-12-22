module

public import USOsuperpolynomial.Defs.Cube

/-!
# The certified face-replacement family
(paper: Section 3 (`sec:family`), Definition 4 (`def:family`), and the
definitions around it)

## Conventions

* **Ambient coordinates.** The paper defines the family `R(I)` for every finite
  coordinate set `I`, and inserts a member of `R(I \ E)` into a face of a member
  of `R(I)`. Here all coordinate sets are finite subsets `I : Finset ι` of one
  ambient type `ι`, and a pair on `Q_I` is stored as functions of ambient
  vertices `ι → Bool`. The members of `R(I)` ignore the coordinates outside `I`:
  their edges in coordinates `i ∉ I` are never outgoing, and their values do not
  depend on the bits outside `I` (`MainResults.cfr_supported`). The paper's
  "identification of the face with `Q_{I \ E}` that deletes the fixed
  coordinates" is therefore evaluation at the same ambient vertex.
* **Edges.** The `i`-edge at `x` is addressed by the pair `(x, i)`; the same
  edge is also addressed by `(flip x i, i)`. A set of certified edges is a
  function `cert x i`; for members of the family it takes the same value at both
  addresses (`MainResults.cfr_cert_symm`).
* A face `F(E, u)` is certified if every edge with exactly one endpoint in it is
  certified and points into it. Such an edge is an `i`-edge with `i ∈ E` at a
  vertex `x` of the face, and it points into the face iff it is not outgoing at
  `x`; `CertifiedFace` is stated at this inner endpoint.
-/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

/-- A USO-certification pair `(A, C)` before any requirement is imposed:
`out` is the outmap of the orientation `A`, and `cert x i = true` says that the
`i`-edge at `x` is certified (paper: Definition 4, "certified USO"; that the
orientation is an acyclic USO is not part of this structure but a theorem about
the members of the family, `MainResults.cfr_isUSOOn` and `cfr_acyclic`). -/
structure CertPair (ι : Type*) where
  /-- `out x i = true` iff the `i`-edge at `x` is outgoing at `x`. -/
  out : Vertex ι → ι → Bool
  /-- `cert x i = true` iff the `i`-edge at `x` belongs to the certified set. -/
  cert : Vertex ι → ι → Bool

namespace CertPair

/-- `h(e)` for the `i`-edge `e` at `x`: bit `i` of the head of `e`
(paper: Section 2). The edge points toward a vertex `v` iff `head x i = v i`. -/
def head (P : CertPair ι) (x : Vertex ι) (i : ι) : Bool :=
  if P.out x i = true then !x i else x i

/-- The face `F(E, u)` is certified in the pair: every edge with exactly one
endpoint in the face is certified and points into the face (paper: Definition 4). -/
def CertifiedFace (P : CertPair ι) (E : Finset ι) (u : Vertex ι) : Prop :=
  ∀ x, InFace E u x → ∀ i ∈ E, P.cert x i = true ∧ P.out x i = false

/-- The uniform orientation toward `v` on the coordinates `I`, with every edge
certified (paper: Section 3, "uniform USO towards `v`", and Definition 4). -/
def uniform (I : Finset ι) (v : Vertex ι) : CertPair ι where
  out x i := decide (i ∈ I) && (x i != v i)
  cert _ i := decide (i ∈ I)

/-- Face replacement (paper: Definition 4, face-replacement rule): replace the
face `F(E, u)` of `P` by the certified USO `B` on the free coordinates.

* An edge in the face (both endpoints in it) takes direction and certification
  from `B`.
* An `i`-edge with both endpoints outside the face keeps its direction; it loses
  its certification if it points away from the face, that is, if `i ∈ E` and
  `h(e) ≠ u_i`.
* All other edges keep direction and certification. -/
def replace (P : CertPair ι) (E : Finset ι) (u : Vertex ι) (B : CertPair ι) : CertPair ι where
  out x i :=
    if InFace E u x ∧ InFace E u (flip x i) then B.out x i else P.out x i
  cert x i :=
    if InFace E u x ∧ InFace E u (flip x i) then B.cert x i
    else if ¬InFace E u x ∧ ¬InFace E u (flip x i) then
      P.cert x i && !(decide (i ∈ E) && (P.head x i != u i))
    else P.cert x i

/-- `x` has a certified escape edge for `F(D, v)`: a certified outgoing edge at
`x` in a coordinate `i ∈ D` with `x_i ≠ v_i` (paper: Section 3, before Lemma 6).
Traversing an outgoing `i`-edge at `x` decreases the Hamming distance to
`F(D, v)` exactly when `i ∈ D` and `x_i ≠ v_i`. -/
def HasEscape (P : CertPair ι) (D : Finset ι) (v x : Vertex ι) : Prop :=
  ∃ i ∈ D, x i ≠ v i ∧ P.out x i = true ∧ P.cert x i = true

/-- `cert(x)`: the number of certified outgoing edges at `x` (paper: Section 5.2). -/
def certCount [Fintype ι] (P : CertPair ι) (x : Vertex ι) : ℕ :=
  (Finset.univ.filter fun i => P.out x i = true ∧ P.cert x i = true).card

/-- The extension by the coordinates `J` towards `v` (paper: Observation 5,
`obs:extend`): every edge in a coordinate of `J` is certified and directed toward
`v`; the other coordinates are as in `B`. -/
def extend (B : CertPair ι) (J : Finset ι) (v : Vertex ι) : CertPair ι where
  out x i := if i ∈ J then x i != v i else B.out x i
  cert x i := if i ∈ J then true else B.cert x i

end CertPair

/-- The certified face-replacement family (paper: Definition 4). `CFR I P` says
that the pair `P` belongs to `R(I)`. It is the smallest family closed under

1. uniform orientations toward any vertex, with every edge certified;
2. replacement of a certified face `F(E, u)`, `E ⊆ I`, of a member of `R(I)` by a
   member of `R(I \ E)`. -/
inductive CFR : Finset ι → CertPair ι → Prop
  | uniform (I : Finset ι) (v : Vertex ι) : CFR I (CertPair.uniform I v)
  | replace {I E : Finset ι} {A B : CertPair ι} (u : Vertex ι) (hE : E ⊆ I)
      (hA : CFR I A) (hcert : A.CertifiedFace E u) (hB : CFR (I \ E) B) :
      CFR I (A.replace E u B)

/-- A unique sink orientation of the cube `Q_I` inside the ambient cube: the
outmap ignores the coordinates outside `I`, orients every `i`-edge with `i ∈ I`,
and every face of `Q_I` has a unique sink. A face of `Q_I` fixes a set `D` of
coordinates of `I`; in the ambient cube the coordinates outside `I` are fixed as
well. For `I = Finset.univ` this is `IsUSO` (`MainResults.isUSOOn_univ`). -/
def IsUSOOn (I : Finset ι) (s : Outmap ι) : Prop :=
  (∀ x, ∀ i ∉ I, s x i = false) ∧
  (∀ x y, (∀ i ∈ I, x i = y i) → s x = s y) ∧
  (∀ x, ∀ i ∈ I, s (flip x i) i = !s x i) ∧
  ∀ (D : Finset ι) (v : Vertex ι),
    ∃! x, (∀ i, i ∈ D ∨ i ∉ I → x i = v i) ∧ ∀ i, i ∉ D → s x i = false

end USOsuperpolynomial
