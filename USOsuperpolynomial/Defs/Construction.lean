module

public import USOsuperpolynomial.Defs.CertifiedFamily

/-!
# The coordinate tree, `SampleUSO`, and routes
(paper: Section 5.1, Definition 8 (`def:coordinate-tree`) and Algorithm 1
(`alg:fill-internal-node`); Section 5.2, Definition 10 (`def:route-tree`))

This file describes the construction of Section 5 deterministically: one
outcome of all random choices (a `Tree`), the certified USO `B_u` assigned to a
node (`Tree.pair`), and the route of a vertex. No probability is involved here;
the distribution of the outcome is defined in `Proofs/Amplify.lean` (`sampT`).

## Conventions

* `Params` holds the two numbers fixed throughout Section 5: `n` and the slope
  `a`. As in the paper, `m = ⌊n^{1/4}⌋`.
* A `Tree` is a node of the coordinate tree together with its subtree and all
  random choices made there. Its coordinate set `I^u` and its depth are not
  stored; they are arguments of `Tree.pair` and `Tree.Valid`, as they are
  determined by the choices at the ancestors.
* Blocks and children are numbered `0, …, k-1` here and `1, …, k` in the paper,
  so the paper's `D_1 ∪ ⋯ ∪ D_j` is `blocksUpTo D (j-1)`. Only `D j` and
  `child j` with `j < k` are meaningful.
* An inner node stores the certified USO `A'` obtained on line 6 of
  Algorithm 1 (after Lemma 6 was applied), not the sample `A` of line 4.
  `Tree.Valid` requires of it exactly the first conclusion of Lemma 6; apart
  from that it may be any member of `R(I)`.
* The faces of `F_j` are replaced in the order of `Finset.toList` (line 9 of
  Algorithm 1 leaves the order open).
* The paper restricts a vertex `x` to the coordinate set of a node; here every
  certified USO is a function of ambient vertices that ignores the coordinates
  outside its coordinate set, so `x` itself is used.
-/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

/-- The number `m = ⌊n^{1/4}⌋` (paper: Proposition 7 and Section 5). -/
noncomputable def quarterRoot (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- The parameters fixed throughout Section 5. -/
structure Params where
  /-- the number `n` of Proposition 7 -/
  n : ℕ
  /-- the slope `a ∈ (0, 1]` with `1/a ∈ ℕ` of Proposition 7 -/
  a : ℝ

namespace Params

/-- `m = ⌊n^{1/4}⌋`: the depth limit of the coordinate tree and the closeness
threshold. -/
noncomputable def m (p : Params) : ℕ := quarterRoot p.n

/-- The size `8m/a` of a block (Definition 8). This is an integer because
`1/a ∈ ℕ`; the floor only makes the definition total. -/
noncomputable def blockSize (p : Params) : ℕ := ⌊8 * (p.m : ℝ) / p.a⌋₊

/-- The number `k = ⌊a|I|/(8m)⌋` of children of a non-leaf node with coordinate
set `I` (Definition 8). -/
noncomputable def numChildren (p : Params) (I : Finset ι) : ℕ :=
  ⌊p.a * (I.card : ℝ) / (8 * (p.m : ℝ))⌋₊

/-- The size of the sets `K` of line 5 of Algorithm 1: `K ⊆ D_j` with
`|D_j \ K| = m - 1`, that is, `|K| = 8m/a - m + 1`. -/
noncomputable def faceSize (p : Params) : ℕ := p.blockSize - p.m + 1

/-- A node of depth `h` with coordinate set `I` is a leaf: `h = m` or
`|I| < 8√n/a` (Definition 8). -/
def IsLeaf (p : Params) (I : Finset ι) (h : ℕ) : Prop :=
  h = p.m ∨ (I.card : ℝ) < 8 * Real.sqrt p.n / p.a

end Params

/-- The union `D_0 ∪ ⋯ ∪ D_j` of the blocks up to and including block `j`
(paper: `D_1 ∪ ⋯ ∪ D_j` with one-based `j`). -/
def blocksUpTo (D : ℕ → Finset ι) (j : ℕ) : Finset ι := (Finset.range (j + 1)).biUnion D

/-- `x` is close to the block `Dj` around the vertex `v`: it differs from `v`
in fewer than `m` coordinates of the block (Section 5.2). Equivalently, `x` lies
in one of the faces of `F_j`. -/
def IsClose (m : ℕ) (v : Vertex ι) (Dj : Finset ι) (x : Vertex ι) : Prop :=
  (Dj.filter fun i => x i ≠ v i).card < m

instance (m : ℕ) (v : Vertex ι) (Dj : Finset ι) (x : Vertex ι) : Decidable (IsClose m v Dj x) :=
  inferInstanceAs (Decidable (_ < _))

/-- A node of the coordinate tree with its subtree and one outcome of the random
choices made there (Definition 8 and Algorithm 1).

* `leaf v`: a leaf with the vertex `v` of line 1.
* `node v A' k D child`: a non-leaf node with the vertex `v` (line 1), the
  certified USO `A'` obtained on line 6, its `k` blocks `D 0, …, D (k-1)` and
  its children `child 0, …, child (k-1)`. -/
inductive Tree (ι : Type*) where
  | leaf (v : Vertex ι)
  | node (v : Vertex ι) (A' : CertPair ι) (k : ℕ) (D : ℕ → Finset ι) (child : ℕ → Tree ι)

namespace Tree

/-- The certified USO `B_u` assigned to the node, where `I` is its coordinate
set (Algorithm 1). At a leaf this is the uniform USO toward `v` (line 3). At a
non-leaf node, for `j = k-1, …, 0` and every `K ⊆ D_j` with `|D_j \ K| = m - 1`,
the face `F(K, v)` of `A'` is replaced by the certified USO of child `j`,
extended from `I \ (D_0 ∪ ⋯ ∪ D_j)` to `I \ K` towards `v` (lines 7–11). -/
noncomputable def pair (p : Params) : Tree ι → Finset ι → CertPair ι
  | leaf v, I => CertPair.uniform I v
  | node v A' k D child, I =>
    (List.range k).foldr
      (fun j acc =>
        ((D j).powersetCard p.faceSize).toList.foldl
          (fun acc K =>
            acc.replace K v
              (((child j).pair p (I \ blocksUpTo D j)).extend (blocksUpTo D j \ K) v))
          acc)
      A'

/-- The tree is a possible outcome for a node of depth `h` with coordinate set
`I` (Definition 8 and Algorithm 1): leaves occur exactly where the leaf rule
holds; a non-leaf node has `k = ⌊a|I|/(8m)⌋` pairwise disjoint blocks of size
`8m/a` inside `I`; its stored `A'` is a member of `R(I)` in which every face
`F(K, v)` of line 5 is certified and every vertex outside such a face has a
certified escape edge for it (first conclusion of Lemma 6); and child `j` is an
outcome for depth `h + 1` and coordinate set `I \ (D_0 ∪ ⋯ ∪ D_j)`. -/
def Valid (p : Params) : Tree ι → Finset ι → ℕ → Prop
  | leaf _, I, h => p.IsLeaf I h
  | node v A' k D child, I, h =>
    ¬p.IsLeaf I h ∧ k = p.numChildren I ∧
    (∀ j < k, D j ⊆ I ∧ (D j).card = p.blockSize) ∧
    (∀ j < k, ∀ j' < j, Disjoint (D j') (D j)) ∧
    CFR I A' ∧
    (∀ j < k, ∀ K ∈ (D j).powersetCard p.faceSize,
      A'.CertifiedFace K v ∧ ∀ x, ¬InFace K v x → A'.HasEscape K v x) ∧
    ∀ j < k, (child j).Valid p (I \ blocksUpTo D j) (h + 1)

/-- One step of the route of `x` (Definition 10) at a node with coordinate set
`I`: the route ends (`none`) at a leaf and at a node none of whose blocks is
close to `x`; otherwise it continues to the child of the first block to which
`x` is close. The result is that child together with its coordinate set. -/
noncomputable def next (p : Params) (x : Vertex ι) : Tree ι → Finset ι → Option (Tree ι × Finset ι)
  | leaf _, _ => none
  | node v _ k D child, I =>
    ((List.range k).find? (fun j => decide (IsClose p.m v (D j) x))).map
      fun j => (child j, I \ blocksUpTo D j)

/-- The node of depth `h` on the route of `x` (Definition 10), with its
coordinate set, where the route starts at the node `T` with coordinate set `I`;
`none` if the route is shorter. -/
noncomputable def routeNode (p : Params) (x : Vertex ι) (T : Tree ι) (I : Finset ι) :
    ℕ → Option (Tree ι × Finset ι)
  | 0 => some (T, I)
  | h + 1 => (routeNode p x T I h).bind fun u => u.1.next p x u.2

/-- The length of the route of `x` starting at this node (Definition 10): the
number of its edges, which is the depth of its last node when it starts at the
root. -/
noncomputable def routeLength (p : Params) : Tree ι → Vertex ι → ℕ
  | leaf _, _ => 0
  | node v _ k D child, x =>
    match (List.range k).find? (fun j => decide (IsClose p.m v (D j) x)) with
    | none => 0
    | some j => (child j).routeLength p x + 1

/-- The two outcomes make the same random choices at the nodes of depth less
than `s` on the route of `x` (Lemma 11, last two sentences). The choices at a
leaf are its vertex `v`; the choices at a non-leaf node are its vertex `v`, its
blocks and the certified USO `A'` of line 6 (which is determined by `v`, the
blocks and the sample of line 4). Nothing is required of nodes off the route or
of depth at least `s`. -/
def SameChoices (p : Params) (x : Vertex ι) : ℕ → Tree ι → Tree ι → Prop
  | 0, _, _ => True
  | _ + 1, leaf v, leaf v' => v = v'
  | s + 1, node v A' k D child, node w B' l E child' =>
    v = w ∧ A' = B' ∧ k = l ∧ (∀ j < k, D j = E j) ∧
    ∀ j, (List.range k).find? (fun j => decide (IsClose p.m v (D j) x)) = some j →
      SameChoices p x s (child j) (child' j)
  | _ + 1, _, _ => False

end Tree

end USOsuperpolynomial
