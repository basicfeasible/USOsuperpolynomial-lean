# Reviewer guide

See also the [README](../README.md) and the statement audit
[COVERAGE.md](COVERAGE.md).

## Current coverage status

All numbered statements of the paper are covered: Theorems 2 and 3, Definition 4,
Observations 5 and 9, Lemmas 6, 11, 12 and 13, Proposition 7, and the
definitions of the coordinate tree, of `SampleUSO` and of routes. Theorems 2
and 3 are proved without any unproved hypothesis, with the constants of the
manuscript (`(1-θ)/30` in Theorem 3; `exp((log n)²/30)/2` in the proof of
Theorem 2). No result from another paper is used as a hypothesis: the fact that
face replacement preserves acyclic USOs (Schurr and Szabó) and the Chernoff
bounds used in Section 4 and in the proof of Lemma 13 are proved here, the
latter in a different way.

The formal proofs follow the manuscript's proofs for Theorem 2, Theorem 3,
Proposition 7 and Lemmas 11 and 12. The proof of Lemma 13 reaches the
manuscript's bound `2p(1+mn)` by a different organization of the union bound;
see "Lemma 13" below.

## Review boundary

To trust Theorem 2 as stated in Lean, read

* the statement [`Paper.main_theorem`](../USOsuperpolynomial/PaperMainTheorem.lean#L35) (6 lines), and
* the definitions it depends on: `Defs/Cube.lean` (69 lines), `Defs/Query.lean`
  (49 lines), `Defs/Probability.lean` (36 lines).

`scripts/CheckPaperPath.lean` fails if the type of `Paper.main_theorem` reaches
a project definition outside these three files. Everything else (the certified
family, hard distributions, the construction, all proofs) is checked by Lean and
need not be read to trust the theorem. What is trusted: the Lean kernel,
Mathlib's definitions (real numbers, `Real.exp`, `Real.log`, `PMF`, `ℝ≥0∞`,
`ℕ∞`), and the match between the Lean statement and the paper.

The same script checks that the following dependencies occur in the proof terms.

| Paper step | Lean declaration | Dependencies checked in the proof term |
|---|---|---|
| Theorem 2 | `Paper.main_theorem` | `PaperPath.theorem2` ← `sink_query_omega_main` ← `sink_query_main` |
| Proof of Theorem 2 from Theorem 3: randomized algorithms, averaging | `sink_query_main` | `det_claim`, `expect_comm`, `exists_of_lt_expect` |
| Proof of Theorem 2: claim for deterministic algorithms | `det_claim` | `degree_main` (Theorem 3 with θ = 0), `markov`, `le_sinkTime` |
| Proof of Theorem 3 from Proposition 7 | `degree_main` | `hard_levels`, `budget`, `cutoff_gt`, `prob_final` |
| Induction over the iterations | `hard_levels` | `base_hard` (base case), `amplify_samp` (Proposition 7) |
| Base case | `base_hard` | `base_count`, `base_const` |
| Proof of Proposition 7 | `amplify_samp` | `Tree.route_short` (Lemma 12), `deep_query` (Lemma 13), `Tree.route_le`, `sampT_valid`, `samp_cfr`, `two_mul_le_sq` |
| Lemma 12 | `Tree.route_short` | `Tree.route_tree` ← `Tree.next_cert` ← `Tree.node_close` (Lemma 11, statement 2); `Tree.routeNode_last`; `Tree.node_far` (Lemma 11, statement 1) |
| Lemma 11 | `Tree.node_far`, `Tree.node_close` | `nodePair_far`, `count_far`; `nodePair_close`, `count_close` |
| Lemma 11, last two sentences | `Tree.route_answer`, `Tree.route_answer_node` | `Tree.out_eq_of_sameChoices` ← `Tree.node_close`, `Tree.node_far`; `Tree.routeNode_last` |
| Lemma 13 | `deep_query` | `claim` (induction on depth) ← `claim_node`; `go_strategy` |
| Lemma 13, one node | `claim_node` | `node_step`, `root_fail` |
| Lemma 13, failure event at a node (the paper's claim and concentration bound) | `root_fail` | `block_prob` ← `seqBlocks_marginal`, `vertex_count` ← `sum_vertex_pow`, `subset_exp` ← `subset_moment`; `seqBlocks_support` |
| Lemma 13, queries below a node | `node_step` | `nodeT_deep`, `node_sim`, `node_sum`, `W_sum`, `kappa_coord` |
| Lemma 13, same answers as the sample of line 4 | `node_sum`, `node_good` | `go_prefix`, `place_spec` (Lemma 6, both properties), `node_far` |
| Observation 9 | `Tree.pair_cfr`, `sampT_cfr`, `sampT_valid` | `nodePair_cfr`; `Inv.step` uses `CFR.extend` (Observation 5) |
| Lemma 6 | `place_faces` | `place_faces_strong` ← `placed_single` ← `conflict_step` |
| Definition 4 gives acyclic USOs | `CFR.good` | `good_uniform`, `good_replace` |

These checks describe the composition; they do not certify that each Lean proof
follows the prose proof line by line.

## Paper-to-Lean map

| Paper result | Lean declarations | Checked content |
|---|---|---|
| Theorem 2 (`thm:main`) | [`Paper.main_theorem`](../USOsuperpolynomial/PaperMainTheorem.lean#L35), [`sink_query_omega`](../USOsuperpolynomial/MainResults.lean#L57), [`sink_query`](../USOsuperpolynomial/MainResults.lean#L46) | There are `c > 0` and `n₀` with expected number of queries at least `exp(c (log n)²)` for `n ≥ n₀`; explicit form `exp((log n)²/30)/2`. |
| Theorem 3 (`thm:degree`) | [`degree`](../USOsuperpolynomial/MainResults.lean#L70) | For `0 ≤ θ < 1` and `n ≥ n₀`: a distribution on acyclic USOs such that every deterministic algorithm queries a vertex of outdegree at most `n^θ` within its first `exp((1-θ)/30 · (log n)²)` queries with probability at most `exp(-(log n)²)`. |
| Definition 4 (`def:family`) | [`CFR`](../USOsuperpolynomial/Defs/CertifiedFamily.lean), [`cfr_supported`](../USOsuperpolynomial/MainResults.lean#L86), [`cfr_cert_symm`](../USOsuperpolynomial/MainResults.lean#L94) | The inductive family; well-definedness of the ambient-coordinate encoding. |
| Paragraph after Definition 4 | [`cfr_isUSOOn`](../USOsuperpolynomial/MainResults.lean#L101), [`cfr_acyclic`](../USOsuperpolynomial/MainResults.lean#L106), [`isUSOOn_univ`](../USOsuperpolynomial/MainResults.lean#L110) | Every member of `R(I)` is an acyclic USO of `Q_I`. Proved, not assumed. |
| Observation 5 (`obs:extend`) | [`extend_mem`](../USOsuperpolynomial/MainResults.lean#L117) | The extension by a set `J` of coordinates towards `v` is in `R(I ∪ J)`. |
| Lemma 6 (`lem:place-faces`) | [`place_faces`](../USOsuperpolynomial/MainResults.lean#L127) | Both properties, for a list of faces through `v`. |
| Proposition 7 (`lem:amplify`) | [`amplify`](../USOsuperpolynomial/MainResults.lean#L144) | `(q, p, ad - 2√n)`-hard for all sizes `1 ≤ d ≤ n` implies `(mq, n²p, ad/8 - 2√n)`-hard, for `n ≥ 3`, `m = ⌊n^{1/4}⌋`, `a ∈ (0,1]`, `1/a ∈ ℕ`, `q n e^{-m/12} ≤ p`. |
| Definition 8, Algorithm 1 | [`Tree`, `Tree.Valid`, `Tree.pair`](../USOsuperpolynomial/Defs/Construction.lean) | Outcomes of the coordinate tree and of `SampleUSO`; the certified USO `B_u`. |
| Observation 9 (`obs:well-defined`) | [`construct_mem`](../USOsuperpolynomial/MainResults.lean#L165) | `B_u ∈ R(I^u)` for every valid outcome. |
| Definition 10 (`def:route-tree`) | [`Tree.next`, `Tree.routeNode`, `Tree.routeLength`](../USOsuperpolynomial/Defs/Construction.lean) | Route of a vertex and its length. |
| Lemma 11 (`lem:node-pair`) | [`node_pair_far`](../USOsuperpolynomial/MainResults.lean#L173), [`node_pair_close`](../USOsuperpolynomial/MainResults.lean#L188), [`route_answer`](../USOsuperpolynomial/MainResults.lean#L206), [`route_answer_node`](../USOsuperpolynomial/MainResults.lean#L219) | Statements 1 and 2; the last two sentences (the answer depends only on the random choices along the route). |
| Lemma 12 (`lem:route-tree`) | [`route_tree`](../USOsuperpolynomial/MainResults.lean#L232), [`route_short`](../USOsuperpolynomial/MainResults.lean#L243) | The inequality along the route; more than `ad/8 - 2√n` certified outgoing edges if the route is shorter than `m`. |
| Lemma 13 (`lem:amp-reaching-depth`) | [`deep_queries`](../USOsuperpolynomial/MainResults.lean#L257) | Probability at most `2p(1+mn)` of a query with route of length `m` among the first `mq` queries. |

## Assumptions and conventions

* **Cube and orientations.** Vertices are functions `ι → Bool`; an orientation
  is given by its outmap `s x i` ("the `i`-edge at `x` is outgoing");
  `IsUSO` requires consistency on both endpoints of every edge and a unique sink
  in every face. For Theorems 2 and 3, `ι = Fin n`.
* **Acyclic** means: no directed closed walk (`Relation.TransGen`).
* **Queries.** A query at `x` returns the directions of all edges at `x`. A
  deterministic algorithm (`Strategy`) maps the list of answers so far to the
  next query and never stops. Queries are numbered from 0; query `t` is among
  the first `Q` queries iff `t + 1 ≤ Q` (`Q` may be real).
* **Counting.** `sinkTime` counts the query at the sink itself; the value is `⊤`
  if the sink is never queried.
* **Randomness.** A randomized algorithm is a probability mass function (`PMF`,
  countable support) over deterministic ones. Expectations and probabilities
  are `ℝ≥0∞`-valued.
* **`exp(Ω(log² n))`** is "there are `c > 0` and `n₀` with the bound
  `exp(c (log n)²)` for all `n ≥ n₀`". `log` is the natural logarithm.
* **Ambient coordinates.** `R(I)` is defined for finite subsets `I` of one type
  `ι`; certified USOs are functions of ambient vertices and ignore coordinates
  outside `I` (`cfr_supported`). The paper's identification of a face with a
  smaller cube, and the restriction `x|_I` of a vertex, are evaluation at the
  same ambient vertex.
* **Certification** is a function of (vertex, coordinate); for members of the
  family both endpoints of an edge agree (`cfr_cert_symm`).
* **Hard distributions.** The bad event is a query with *at most* `t` certified
  outgoing edges; hardness is for deterministic algorithms. "Of dimension `d`"
  is rendered as "on a coordinate set of size `d`", and Proposition 7 is stated
  for all coordinate sets of size `1 ≤ d ≤ n` of an arbitrary finite ambient
  type. `n` is a parameter and need not equal the size of the ambient type.
* **`1/a ∈ ℕ`** is the hypothesis `∃ c : ℕ, 1 / a = c`. It makes the block size
  `8m/a` an integer; `Params.blockSize` is defined with a floor only to be total.
* **Construction.** Blocks and children are numbered from 0, so the paper's
  `(j-1)m` in Lemma 11 is `j * m`. A node of an outcome tree stores the
  certified USO `A'` of line 6 and is required to satisfy the first property of
  Lemma 6; the order of line 9 is `Finset.toList`.

## Lemma 13: how the formal proof is organized

Entry points: [`deep_queries`](../USOsuperpolynomial/MainResults.lean#L257) and `deep_query`
in `Proofs/Amplify.lean`, with `Proofs/Sampling.lean` and `Proofs/Player.lean`.

* **The distribution** is `sampT` (outcome trees) and `samp` (the certified USO
  of the root), by recursion on the remaining depth `r = m - h`. A leaf draws
  `v` uniformly. A non-leaf node draws `A` from the given hard distribution,
  `v` uniformly and the blocks (`seqBlocks`), applies Lemma 6 (`place`, one
  fixed choice for every input, obtained from `place_faces_strong`) and draws
  the children independently (`nodeT`). Sampled trees are valid outcomes
  (`sampT_valid`).
* **What corresponds to the paper's claim** ("a node is consistent with
  probability at least `1 - 2p`"): `root_fail` bounds by
  `ε = p + q n e^{-m/12} ≤ 2p` the probability that one of the first `q` queries
  against the sample `A` of line 4 has at most `a|I| - 2√n` certified outgoing
  edges (hardness, `p`) or has fewer than `m` certified outgoing edges pointing
  towards `v` in some block (concentration bound, `q n e^{-m/12}`). Outside this
  event, `node_good` and `node_sum` show, using both properties of Lemma 6 and
  Lemma 11, that the first `q` queries at the node get the answers of `A` and
  are close to no block, so their routes end at the node. The auxiliary USO of
  the paper appears as the run of the algorithm against `A`.
* **What differs.** The paper fixes all random choices outside the subtree of a
  node and takes a union bound over the first `1 + mn` distinct nodes visited.
  The formal proof is an induction on `r` (`claim`, `claim_node`, `node_step`):
  for algorithms that may stop and make at most `r q` queries, the probability
  of querying a vertex whose route below the node has length `r` is at most the
  expectation of `ε · N(t)`, where `t` is the number of queries, `N(0) = 0` and
  `N(t) = 1 + n⌊t/q⌋` bounds the number of nodes visited. The step uses that a
  vertex with a long route is routed to a child (`nodeT_deep`), a derived
  algorithm for one child that simulates everything else (`node_sim`), and the
  independence of the children (`kappa_coord`). At the root `N(mq) = 1 + mn`,
  which gives `2p(1 + mn)`.
* **Concentration bound.** The paper applies two Chernoff bounds (for the
  hypergeometric and the binomial distribution) and obtains `2e^{-m/12}` per
  query and block, with at most `n/2` blocks. The formal proof bounds the
  moment `E[(2/3)^X]` of the number `X` of certified outgoing edges in the block
  that point towards `v` (`vertex_count`, `subset_exp`, `subset_moment`) and
  obtains `e^{-m/12}` per query and block, with at most `n` blocks. The total
  `q n e^{-m/12}` is the same.
* **Technical devices** that do not occur in the paper: `fix` (and `fixT` for
  trees, `bl` for block families) replace an object outside the intended set by
  a fixed member, which makes the node construction total and changes nothing
  on the support.

## Checks

| Command | Purpose |
|---|---|
| `lake build` | Compiles every module (all are imported from `USOsuperpolynomial.lean`). |
| `grep` for `sorry` | No `sorry` in the sources. |
| `lake env lean scripts/CheckAxioms.lean` | Every declaration owned by a project module uses only `propext`, `Classical.choice`, `Quot.sound`. |
| `lake env lean scripts/CheckPaperPath.lean` | (a) The dependencies in the table above occur in the proof terms. (b) The type of `Paper.main_theorem` reaches only `Defs/Cube`, `Defs/Query`, `Defs/Probability`. |
| `lake env lean scripts/CheckExamples.lean` | `#guard` tests on Figure 1 and on the query-indexing conventions. Regressions, not proofs. |

All five are run by `sh scripts/check.sh`.

## Alignment record

* Audited: the authors' manuscript of 22 December 2026 (SHA-256 of the source
  file `80387707ace456b907967505fddbbbf9a072be5359065fe57974b9855f5ebe0d`).
* Date: 2026-12-22.
* The formalization and the comparison with the manuscript were done with an AI
  assistant (Claude).
* **Independent statement check (automated, by AI assistants; not a human
  certification).** Run on 2026-12-22 on the final statements. Agent A received
  only the Lean code of `Defs/` and the statements of `MainResults.lean` and
  `PaperMainTheorem.lean`, with all comments, docstrings and proofs removed, and
  wrote a plain-language version. Agent B received only the manuscript and A's
  text, with the pairing of items, and compared them. Verdicts:

  | Paper item | Verdict | Discrepancies and resolution |
  |---|---|---|
  | Cube, faces, USO, acyclic, query model | equivalent | Zero-based queries; algorithms never stop. Documented above. |
  | Randomized algorithms | equivalent, formally narrower class | Countably supported distributions over deterministic algorithms (`PMF`). Documented above; not changed. |
  | Theorem 2 | equivalent | `c` and `n₀` do not depend on the algorithm (the uniform reading of `Ω`, which is what the proof gives). |
  | Theorem 3 | equivalent | Real query budget read as `t + 1 ≤ exp(…)`. |
  | Uniform USO, Definition 4, escape edges | equivalent | Ambient coordinates; properties built into the paper's objects are theorems (`cfr_isUSOOn`, `cfr_acyclic`, `cfr_cert_symm`, `cfr_supported`). |
  | Observation 5 | equivalent | — |
  | Lemma 6 | equivalent | The list of faces may be empty or contain repeats. |
  | Hard distributions | equivalent | Coordinate sets of size `d` instead of dimension `d`; the transfer between the two is not a stated theorem. Documented above. |
  | Proposition 7 | equivalent, Lean marginally stronger | No assumption `p ≤ 1`. Documented in the docstring and COVERAGE. |
  | Definition 8, Algorithm 1, `B_u` | different in kind; deterministic content equivalent | `Tree`/`Tree.Valid` describe single outcomes; the sample `A` of line 4 is not recorded and valid trees are a superset of the outcomes. The random process is `sampT` in `Proofs/Amplify.lean`, which was not part of this check. Documented in COVERAGE. |
  | Observation 9 | equivalent, Lean more general | — |
  | Definition 10 | equivalent | — |
  | Lemma 11, statements 1 and 2 | equivalent | Zero-based `j`. |
  | Lemma 11, last two sentences | equivalent in content, Lean more general | Checked in a second run of the same two-agent procedure on 2026-12-22, after `route_answer`, `route_answer_node` and `Tree.SameChoices` had been added, against the precise form given in the paper's proof. The choices recorded at a node are `v`, the blocks and `A'`; the sample `A` of line 4 enters only through `A'`. `n ≥ 3` and `1/a ∈ ℕ` are the standing assumptions of Proposition 7. Both statements compare two valid outcomes of the construction; they do not cover the auxiliary USO of the paper's proof of Lemma 13, in which the subtree of a node is replaced by a single certified USO. The Lean proof of Lemma 13 does not use that auxiliary USO (see "Lemma 13" above), so nothing was changed. |
  | Lemma 12 | equivalent, Lean more general | `|I₀| ≤ n` not needed. |
  | Lemma 13 | Lean weaker as a statement about the construction | Existence of a distribution on valid outcomes with the bound; nothing in the statement ties it to the explicit distribution. Sufficient for Proposition 7. Documented in the docstring and COVERAGE; not changed. |

  No discrepancy required a change of a Lean statement.
