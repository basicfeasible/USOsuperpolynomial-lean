module

public import USOsuperpolynomial.Proofs.Sink
public import USOsuperpolynomial.Defs.Hardness

/-!
# Catalog of the paper's statements

One theorem per numbered statement of *Finding the sink of an acyclic unique
sink orientation takes superpolynomial time*, in paper order. Each statement is written
in terms of `Defs/` only and refers to its proof in `Proofs/`.

* Numbering: the manuscript uses one counter for all statements, starting with
  Question 1. Proposition 7 has the label `lem:amplify`.
* Theorem 2 is stated twice: `sink_query` with the explicit bound `q/2`,
  `q = exp((log n)²/30)`, of the paper's proof, and `sink_query_omega` in the
  form `exp(Ω(log² n))`.
* Lemma 11 is split into `node_pair_far` and `node_pair_close` (its two
  numbered statements) and `route_answer`, `route_answer_node` (its last two
  sentences); Lemma 12 into `route_tree` and `route_short`.
* Lemma 13 is `deep_queries`. It asserts the existence of a distribution on
  outcomes of the construction with the stated bound; the distribution is the
  one of Definition 8 and Algorithm 1, defined in `Proofs/Amplify.lean`
  (`sampT`). Its proof is organized differently from the paper's; see
  `docs/REVIEW.md`.
* "For all sufficiently large `n`" is rendered as "there is `n₀` such that for
  all `n ≥ n₀`".
* A vertex `x` restricted to a coordinate set is `x` itself (ambient
  coordinates, see `Defs/CertifiedFamily.lean`).
-/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal
open Real

/-! ## Section 1 (`thm:main`, `thm:degree`) -/

/-- Theorem 2 (`thm:main`), with the bound established in its proof: for all
sufficiently large `n` and every randomized algorithm `ν` (a distribution over
deterministic algorithms) there is an acyclic USO `s` of the `n`-cube on which
the expected number of queries until the sink is queried (counting that query)
is at least `q/2`, where `q = exp((log n)²/30)`. -/
theorem sink_query :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (1 / 30 * (log n) ^ 2) / 2)
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) :=
  sink_query_main

/-- Theorem 2 (`thm:main`) as stated: there is a constant `c > 0` such that for
all sufficiently large `n` and every randomized algorithm there is an acyclic
USO of the `n`-cube on which the algorithm makes at least `exp(c (log n)²)`
queries in expectation until it queries the sink. -/
theorem sink_query_omega :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (c * (log n) ^ 2))
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) :=
  USOsuperpolynomial.sink_query_omega_main

/-- Theorem 3 (`thm:degree`): for every fixed `0 ≤ θ < 1` and all sufficiently
large `n` there is a distribution `μ` on acyclic USOs of the `n`-cube such that
every deterministic algorithm has probability at most `exp(-(log n)²)` of
querying a vertex of outdegree at most `n^θ` within its first
`exp((1-θ)/30 · (log n)²)` queries. Query number `t` (zero-based) is among the
first `Q` queries iff `t + 1 ≤ Q`. -/
theorem degree (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ : PMF (Outmap (Fin n)),
      (∀ s ∈ μ.support, IsUSO s ∧ IsAcyclic s) ∧
      ∀ S : Strategy (Fin n),
        Prob μ (fun s => ∃ t : ℕ, (t : ℝ) + 1 ≤ exp ((1 - θ) / 30 * (log n) ^ 2) ∧
            ((outdeg s (query S s t) : ℕ) : ℝ) ≤ (n : ℝ) ^ θ)
          ≤ ENNReal.ofReal (exp (-(log n) ^ 2)) :=
  degree_main θ hθ0 hθ1

/-! ## Section 3 (`def:family`, `obs:extend`, `lem:place-faces`) -/

variable {ι : Type*} [DecidableEq ι]

/-- Definition 4 (`def:family`), well-definedness of the encoding: a member of
`R(I)` has no outgoing and no certified edge in a coordinate outside `I`, and
does not depend on the bits outside `I`. -/
theorem cfr_supported {I : Finset ι} {P : CertPair ι} (hP : CFR I P) :
    (∀ x, ∀ i ∉ I, P.out x i = false ∧ P.cert x i = false) ∧
    ∀ x y, (∀ i ∈ I, x i = y i) → P.out x = P.out y ∧ P.cert x = P.cert y :=
  ⟨fun x i hi => ⟨hP.good.out_off x i hi, hP.good.cert_off x i hi⟩,
    fun x y h => ⟨hP.good.out_congr x y h, hP.good.cert_congr x y h⟩⟩

/-- Definition 4 (`def:family`), well-definedness of the encoding: certification
is a property of the edge, i.e. it is the same at both endpoints. -/
theorem cfr_cert_symm {I : Finset ι} {P : CertPair ι} (hP : CFR I P) (x : Vertex ι) (i : ι) :
    P.cert (flip x i) i = P.cert x i :=
  hP.good.cert_symm x i

/-- Section 3, paragraph after Definition 4 ("`R` is thus a well-defined family
of certified USOs"), USO part: every member of `R(I)` is a USO of `Q_I`. The
paper derives this from a lemma of Schurr and Szabó; here it is proved. -/
theorem cfr_isUSOOn {I : Finset ι} {P : CertPair ι} (hP : CFR I P) : IsUSOOn I P.out :=
  hP.good.isUSOOn

/-- Section 3, paragraph after Definition 4, acyclicity part: every member of
`R(I)` is acyclic. -/
theorem cfr_acyclic {I : Finset ι} {P : CertPair ι} (hP : CFR I P) : IsAcyclic P.out :=
  hP.good.acyclic

/-- For the full coordinate set, `IsUSOOn` is the paper's notion of a USO. -/
theorem isUSOOn_univ [Fintype ι] (s : Outmap ι) : IsUSOOn Finset.univ s ↔ IsUSO s :=
  isUSOOn_univ_iff s

/-- Observation 5 (`obs:extend`): for `A ∈ R(I)`, a set `J` of coordinates
disjoint from `I` and a vertex `v`, the extension of `A` from `I` to `I ∪ J`
towards `v` (edges in coordinates of `I` as in `A`; edges in coordinates of `J`
certified and pointing towards `v`) is in `R(I ∪ J)`. -/
theorem extend_mem {I : Finset ι} {P : CertPair ι} (hP : CFR I P) (J : Finset ι)
    (hJ : Disjoint J I) (v : Vertex ι) : CFR (I ∪ J) (P.extend J v) :=
  hP.extend J hJ v

/-- Lemma 6 (`lem:place-faces`): let `A ∈ R(I)` and let `F_k = F(D_k, v)` be
faces containing a common vertex `v`. There is `A' ∈ R(I)` such that
(1) every `F_k` is certified in `A'` and every vertex outside `F_k` has a
certified escape edge for `F_k`; (2) at every vertex that has a certified escape
edge for each `F_k` in `A`, the certified USOs `A` and `A'` give the same
answer. -/
theorem place_faces {I : Finset ι} {P : CertPair ι} (hP : CFR I P) (v : Vertex ι)
    (Ds : List (Finset ι)) (hDs : ∀ D ∈ Ds, D ⊆ I) :
    ∃ P' : CertPair ι, CFR I P' ∧
      (∀ D ∈ Ds, P'.CertifiedFace D v ∧ ∀ x, ¬InFace D v x → P'.HasEscape D v x) ∧
      ∀ x, (∀ D ∈ Ds, P.HasEscape D v x) → P'.out x = P.out x :=
  let ⟨P', h1, h2, h3, _⟩ := place_faces_strong v Ds hP hDs
  ⟨P', h1, h2, h3⟩

/-! ## Section 4 (`lem:amplify`) -/

/-- Proposition 7 (`lem:amplify`): let `n ≥ 3`, `a ∈ (0, 1]` with `1/a ∈ ℕ`,
`m = ⌊n^{1/4}⌋` and `q n e^{-m/12} ≤ p`. If for every `d ∈ {1, …, n}` there is a
`(q, p, a d - 2√n)`-hard distribution of dimension `d`, then for every such `d`
there is an `(m q, n² p, a d / 8 - 2√n)`-hard distribution of dimension `d`.
Dimension `d` is rendered as "on every coordinate set `I` of size `d`" inside an
arbitrary finite ambient type `ι`. The paper's assumption `p ∈ [0, 1]` is not
needed. -/
theorem amplify {ι : Type*} [DecidableEq ι] [Fintype ι] (n : ℕ) (a : ℝ) (q : ℕ) (p : ℝ)
    (hn : 3 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1) (hinv : ∃ c : ℕ, 1 / a = c)
    (hp : (q : ℝ) * n * exp (-((quarterRoot n : ℝ) / 12)) ≤ p)
    (hyp : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      ∃ μ : PMF (CertPair ι), IsHard I μ q p (a * I.card - 2 * Real.sqrt n)) :
    ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      ∃ μ : PMF (CertPair ι),
        IsHard I μ (quarterRoot n * q) ((n : ℝ) ^ 2 * p)
          (a * I.card / 8 - 2 * Real.sqrt n) :=
  amplify_claim n a q p hn ha ha1 hinv hp hyp

/-! ## Section 5 (`obs:well-defined`, `lem:node-pair`, `lem:route-tree`,
`lem:amp-reaching-depth`)

Throughout, `p : Params` holds `n` and `a`, and `p.m = ⌊n^{1/4}⌋`. A `Tree` is a
node of the coordinate tree with one outcome of the random choices in its
subtree, `T.Valid p I h` says that it is a possible outcome at depth `h` with
coordinate set `I`, and `T.pair p I` is the certified USO assigned to it. -/

/-- Observation 9 (`obs:well-defined`): for every node `u`, the call
`SampleUSO(u)` is well defined and returns a certified USO in `R(I^u)`. -/
theorem construct_mem (p : Params) (T : Tree ι) (I : Finset ι) (h : ℕ)
    (hT : T.Valid p I h) : CFR I (T.pair p I) :=
  Tree.pair_cfr p T I h hT

/-- Lemma 11 (`lem:node-pair`), statement 1: let `u` be a non-leaf node with `k`
children, `v` the vertex of line 1 and `A'` the certified USO of line 6. If `x`
is close to no block of `u`, then `B_u` and `A'` give the same answer at `x`,
and `cert_{B_u}(x) ≥ k m`. -/
theorem node_pair_far [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a) (ha1 : p.a ≤ 1)
    (hinv : ∃ c : ℕ, 1 / p.a = c) (v : Vertex ι) (A' : CertPair ι) (k : ℕ)
    (D : ℕ → Finset ι) (child : ℕ → Tree ι) (I : Finset ι) (h : ℕ)
    (hT : (Tree.node v A' k D child).Valid p I h) (x : Vertex ι)
    (hx : ∀ j < k, ¬IsClose p.m v (D j) x) :
    ((Tree.node v A' k D child).pair p I).out x = A'.out x ∧
    k * p.m ≤ ((Tree.node v A' k D child).pair p I).certCount x :=
  Tree.node_far p ⟨hn, ha, ha1, hinv⟩ hT hx

/-- Lemma 11 (`lem:node-pair`), statement 2: let block `j` be the first block of
`u` to which `x` is close. In `B_u`, all edges at `x` in the coordinates of the
blocks up to and including `j` point towards `v`; in the remaining coordinates
the answer at `x` is that of `B_{u_j}`; and
`cert_{B_u}(x) ≥ j m + cert_{B_{u_j}}(x)`. Here `j` is zero-based, so `j` is the
paper's `j - 1`. -/
theorem node_pair_close [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a)
    (ha1 : p.a ≤ 1) (hinv : ∃ c : ℕ, 1 / p.a = c) (v : Vertex ι) (A' : CertPair ι) (k : ℕ)
    (D : ℕ → Finset ι) (child : ℕ → Tree ι) (I : Finset ι) (h : ℕ)
    (hT : (Tree.node v A' k D child).Valid p I h) (x : Vertex ι) (j : ℕ) (hj : j < k)
    (hx : IsClose p.m v (D j) x) (hfirst : ∀ j' < j, ¬IsClose p.m v (D j') x) :
    (∀ i ∈ blocksUpTo D j,
      ((Tree.node v A' k D child).pair p I).out x i = (x i != v i)) ∧
    (∀ i ∉ blocksUpTo D j, ((Tree.node v A' k D child).pair p I).out x i =
      ((child j).pair p (I \ blocksUpTo D j)).out x i) ∧
    j * p.m + ((child j).pair p (I \ blocksUpTo D j)).certCount x ≤
      ((Tree.node v A' k D child).pair p I).certCount x :=
  Tree.node_close p ⟨hn, ha, ha1, hinv⟩ hT hj hx hfirst

/-- Lemma 11 (`lem:node-pair`), second to last sentence: the answer at `x` in
`B_r` depends only on the random choices along the route of `x`. Formally: if
two outcomes `T`, `T'` make the same random choices at all nodes of the route of
`x` (`SameChoices` up to depth `routeLength + 1`, i.e. including the last node),
then their root USOs give the same answer at `x`. -/
theorem route_answer [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a) (ha1 : p.a ≤ 1)
    (hinv : ∃ c : ℕ, 1 / p.a = c) (x : Vertex ι) (T T' : Tree ι) (I₀ : Finset ι)
    (hT : T.Valid p I₀ 0) (hT' : T'.Valid p I₀ 0)
    (hs : Tree.SameChoices p x (T.routeLength p x + 1) T T') :
    (T.pair p I₀).out x = (T'.pair p I₀).out x :=
  Tree.route_answer p ⟨hn, ha, ha1, hinv⟩ x T T' I₀ hT hT' hs

/-- Lemma 11 (`lem:node-pair`), last sentence: for each node `u` on the route of
`x`, the answer at `x` in `B_r` depends on the certified USO assigned to `u`
only through its answer at `x`. Formally: if two outcomes make the same random
choices at the nodes of depth less than `s` on the route of `x`, and the
certified USOs assigned to the nodes of depth `s` on the route give the same
answer at `x`, then the root USOs give the same answer at `x`. -/
theorem route_answer_node [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a)
    (ha1 : p.a ≤ 1) (hinv : ∃ c : ℕ, 1 / p.a = c) (x : Vertex ι) (s : ℕ) (T T' : Tree ι)
    (I₀ : Finset ι) (hT : T.Valid p I₀ 0) (hT' : T'.Valid p I₀ 0)
    (hs : Tree.SameChoices p x s T T') (U U' : Tree ι) (I I' : Finset ι)
    (hu : T.routeNode p x I₀ s = some (U, I)) (hu' : T'.routeNode p x I₀ s = some (U', I'))
    (hout : (U.pair p I).out x = (U'.pair p I').out x) :
    (T.pair p I₀).out x = (T'.pair p I₀).out x :=
  Tree.route_answer_node p ⟨hn, ha, ha1, hinv⟩ x s T T' I₀ hT hT' hs hu hu' hout

/-- Lemma 12 (`lem:route-tree`), the inequality: let `u` be the node of depth
`h` on the route of `x`, with coordinate set `I`, where the route starts at the
root `r` with coordinate set `I₀` of size `d`. Then
`cert_{B_r}(x) ≥ a(d - |I|)/8 - h m + cert_{B_u}(x)`. -/
theorem route_tree [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a) (ha1 : p.a ≤ 1)
    (hinv : ∃ c : ℕ, 1 / p.a = c) (T : Tree ι) (I₀ : Finset ι) (hT : T.Valid p I₀ 0)
    (x : Vertex ι) (h : ℕ) (U : Tree ι) (I : Finset ι)
    (hu : T.routeNode p x I₀ h = some (U, I)) :
    p.a * ((I₀.card : ℝ) - I.card) / 8 - h * p.m + ((U.pair p I).certCount x : ℝ) ≤
      ((T.pair p I₀).certCount x : ℝ) :=
  (Tree.route_tree p ⟨hn, ha, ha1, hinv⟩ T I₀ hT x h U I hu).2

/-- Lemma 12 (`lem:route-tree`), last statement: if the route of `x` has length
less than `m`, then `x` has more than `a d / 8 - 2√n` certified outgoing edges
in `B_r`. -/
theorem route_short [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a) (ha1 : p.a ≤ 1)
    (hinv : ∃ c : ℕ, 1 / p.a = c) (T : Tree ι) (I₀ : Finset ι) (hT : T.Valid p I₀ 0)
    (x : Vertex ι) (hx : T.routeLength p x < p.m) :
    p.a * (I₀.card : ℝ) / 8 - 2 * Real.sqrt p.n < ((T.pair p I₀).certCount x : ℝ) :=
  Tree.route_short p ⟨hn, ha, ha1, hinv⟩ T I₀ hT x hx

/-- Lemma 13 (`lem:amp-reaching-depth`): under the assumptions of
Proposition 7, on every coordinate set `I` of size at most `n` there is a
distribution `τ` on outcomes of the construction such that every deterministic
algorithm making at most `m q` queries to the root USO has probability at most
`2p(1 + mn)` of querying a vertex whose route has length `m`. The distribution
is that of Definition 8 and Algorithm 1 with the given hard distributions on
line 4 (`sampT` in `Proofs/Amplify.lean`); the statement only records that it is
supported on valid outcomes. -/
theorem deep_queries [Fintype ι] (p : Params) (hn : 3 ≤ p.n) (ha : 0 < p.a) (ha1 : p.a ≤ 1)
    (hinv : ∃ c : ℕ, 1 / p.a = c) (q : ℕ) (pr : ℝ)
    (hpr : (q : ℝ) * p.n * exp (-((p.m : ℝ) / 12)) ≤ pr)
    (hyp : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ p.n →
      ∃ μ : PMF (CertPair ι), IsHard I μ q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (I : Finset ι) (hIn : I.card ≤ p.n) :
    ∃ τ : PMF (Tree ι), (∀ T ∈ τ.support, T.Valid p I 0) ∧
      ∀ S : Strategy ι,
        Prob τ (fun T => ∃ k < p.m * q,
            T.routeLength p (query S (T.pair p I).out k) = p.m) ≤
          ENNReal.ofReal (2 * pr * (1 + (p.m : ℝ) * p.n)) :=
  deep_query_exists p ⟨hn, ha, ha1, hinv⟩ q pr hpr hyp I hIn

end USOsuperpolynomial
