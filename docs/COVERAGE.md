# Coverage: statement audit

See also the [README](../README.md) and the reviewer guide [REVIEW.md](REVIEW.md).

Audited: the authors' manuscript of 22 December 2026 (SHA-256 of the source file
`80387707ace456b907967505fddbbbf9a072be5359065fe57974b9855f5ebe0d`).
The paper has one counter for all numbered blocks, 13 in total (Question 1 to
Lemma 13); the 12 statements among them are all covered.
The comparison was made by an AI assistant; see the alignment record in
REVIEW.md.

## Numbered statements

| Manuscript statement | Formal entry points | Alignment checked |
|---|---|---|
| Question 1 (Szabó and Welzl) | — | A question, not a statement. Theorem 2 answers it negatively. |
| Theorem 2 (`thm:main`) | [`Paper.main_theorem`](../USOsuperpolynomial/PaperMainTheorem.lean#L35); [`sink_query`](../USOsuperpolynomial/MainResults.lean#L46), [`sink_query_omega`](../USOsuperpolynomial/MainResults.lean#L57) | Quantifier order (all large `n`, every randomized algorithm, there is an acyclic USO); expectation of the number of queries up to and including the sink query; randomized algorithm = distribution over deterministic ones, as in the paper's proof. `exp(Ω(log² n))` is "there is `c > 0` with `exp(c (log n)²)` for all large `n`"; `sink_query` gives the bound `exp((log n)²/30)/2` of the proof. `IsUSO` and `IsAcyclic` on the `n`-cube `Fin n → Bool`. |
| Theorem 3 (`thm:degree`) | [`degree`](../USOsuperpolynomial/MainResults.lean#L70) | `0 ≤ θ < 1` fixed, all large `n`; distribution supported on acyclic USOs of dimension `n`; any deterministic algorithm; outdegree **at most** `n^θ`; "within its first `exp((1-θ)/30 · log² n)` queries" as `t + 1 ≤ exp(…)` for the zero-based query number `t`; bound `exp(-(log n)²)`. |
| Definition 4 (`def:family`) | [`CFR`](../USOsuperpolynomial/Defs/CertifiedFamily.lean), `CertPair.uniform`, `CertPair.replace`, `CertPair.CertifiedFace`; [`cfr_supported`](../USOsuperpolynomial/MainResults.lean#L86), [`cfr_cert_symm`](../USOsuperpolynomial/MainResults.lean#L94) | Uniform USOs with every edge certified; certified face; the three cases of the face-replacement rule, including loss of certification exactly for edges with both endpoints outside the face that point away from it (`i ∈ E`, head bit `≠ u_i`). Encoding in ambient coordinates. Checked on Figure 1 by `scripts/CheckExamples.lean`. |
| Observation 5 (`obs:extend`) | [`extend_mem`](../USOsuperpolynomial/MainResults.lean#L117); `CertPair.extend` | `J` disjoint from `I`, vertex `v`; edges in coordinates of `I` as in `A`, edges in coordinates of `J` certified and pointing towards `v`; result in `R(I ∪ J)`. |
| Lemma 6 (`lem:place-faces`) | [`place_faces`](../USOsuperpolynomial/MainResults.lean#L127) | Any finite list of faces `F(D_k, v)` through one vertex `v` with `D_k ⊆ I`; property 1 (each face certified, every outside vertex has a certified escape edge); property 2 (same answer at vertices having escape edges for all faces in `A`). |
| Proposition 7 (`lem:amplify`) | [`amplify`](../USOsuperpolynomial/MainResults.lean#L144) | `n ≥ 3`, `a ∈ (0,1]`, `1/a ∈ ℕ`, `q n e^{-⌊n^{1/4}⌋/12} ≤ p`; hypothesis and conclusion for all `d ∈ {1, …, n}`; parameters `(q, p, ad - 2√n)` and `(⌊n^{1/4}⌋ q, n² p, ad/8 - 2√n)`; "at most `t`" convention. **Differences:** dimension `d` is "every coordinate set of size `d`" in an ambient type; `p ∈ [0,1]` is not assumed (Lean statement slightly stronger). |
| Definition 8 (`def:coordinate-tree`) | [`Tree`](../USOsuperpolynomial/Defs/Construction.lean), `Tree.Valid`, `Params` | Leaf rule (`depth = m` or `|I| < 8√n/a`), `k = ⌊a|I|/(8m)⌋` children, pairwise disjoint blocks of size `8m/a`, coordinate set of child `j`. **Difference:** `Tree.Valid` describes single outcomes; the uniform random choice of the blocks is in `Proofs/` (see "Additional claims"). |
| Observation 9 (`obs:well-defined`) | [`construct_mem`](../USOsuperpolynomial/MainResults.lean#L165) | For every valid outcome, at every depth and coordinate set, the certified USO assigned to the node is in `R(I)`. |
| Definition 10 (`def:route-tree`) | `Tree.next`, `Tree.routeNode`, `Tree.routeLength`, `IsClose` | Closeness (`< m` differing coordinates in the block); first close block; route ends at leaves and at nodes with no close block. |
| Lemma 11 (`lem:node-pair`) | [`node_pair_far`](../USOsuperpolynomial/MainResults.lean#L173), [`node_pair_close`](../USOsuperpolynomial/MainResults.lean#L188), [`route_answer`](../USOsuperpolynomial/MainResults.lean#L206), [`route_answer_node`](../USOsuperpolynomial/MainResults.lean#L219) | Statement 1: same answer as `A'`, `cert ≥ km`. Statement 2: edges in the blocks up to the first close one point towards `v`, remaining coordinates as in the child, `cert_{B_u}(x) ≥ (j-1)m + cert_{B_{u_j}}(x)` (zero-based `j` in Lean). Last two sentences: [`route_answer`](../USOsuperpolynomial/MainResults.lean#L206), [`route_answer_node`](../USOsuperpolynomial/MainResults.lean#L219), with "same random choices at the nodes of depth `< s` on the route" as `Tree.SameChoices`; the choices at a node are `v`, the blocks and `A'` (the sample `A` of line 4 enters only through `A'`). |
| Lemma 12 (`lem:route-tree`) | [`route_tree`](../USOsuperpolynomial/MainResults.lean#L232), [`route_short`](../USOsuperpolynomial/MainResults.lean#L243) | Inequality for the node of depth `h` on the route; strict bound `> ad/8 - 2√n` for routes of length `< m`. |
| Lemma 13 (`lem:amp-reaching-depth`) | [`deep_queries`](../USOsuperpolynomial/MainResults.lean#L257) | At most `mq` queries, deterministic algorithm, route of length `m`, bound `2p(1+mn)`. **Difference:** the Lean statement asserts the existence of a distribution on valid outcomes with this bound; the distribution is the one of the construction (`sampT`). The proof is organized differently (REVIEW.md). |

## Additional claims and conventions

| Claim in running text | Status |
|---|---|
| Section 3: the uniform USO towards `v` is an acyclic USO | Proved as part of [`cfr_isUSOOn`](../USOsuperpolynomial/MainResults.lean#L101), [`cfr_acyclic`](../USOsuperpolynomial/MainResults.lean#L106). |
| Section 3, after Definition 4: `R` is a well-defined family of certified USOs (from Schurr and Szabó, Lemma 5) | Proved, not assumed: [`cfr_isUSOOn`](../USOsuperpolynomial/MainResults.lean#L101), [`cfr_acyclic`](../USOsuperpolynomial/MainResults.lean#L106), [`isUSOOn_univ`](../USOsuperpolynomial/MainResults.lean#L110). |
| Section 4: definition of `(q, p, t)`-hard distributions | `IsHard` (`Defs/Hardness.lean`), for a coordinate set instead of a dimension. |
| Section 4: "every certified outgoing edge is an outgoing edge" | Proved (`certCount_le_outdeg`). |
| Section 1: proof of Theorem 2 from Theorem 3 | Proved (`det_claim`, `sink_query_main`), with `θ = 0`. |
| Section 4: proof of Theorem 3 from Proposition 7, including the base case and all "for sufficiently large `n`" estimates | Proved (`base_hard`, `hard_levels`, `degree_main`, `Proofs/Estimates.lean`), with `j = ⌈(1-θ) log n / 6⌉`. The Chernoff bound of the base case is proved by counting. |
| Definition 8 and Algorithm 1 as a random process | `sampT` and `samp` (`Proofs/Amplify.lean`): uniform `v`; `A` from the given hard distribution; `A'` chosen once for every input by Lemma 6 (`place`); children independent. The blocks are drawn one after another, each uniformly among the subsets of the right size of the remaining coordinates (`seqBlocks`), instead of uniformly among all tuples of pairwise disjoint subsets. These are the same distribution; this equality is not proved in Lean. What is proved and used: the blocks are pairwise disjoint subsets of the right size (`seqBlocks_support`) and each block is a uniformly random subset of `I` (`seqBlocks_marginal`). Sampled trees are valid outcomes (`sampT_valid`). |
| Section 5.3: proof of Proposition 7 from Lemmas 12 and 13 | Proved in this form (`amplify_samp`). |
| Proof of Lemma 13: concentration bound via two Chernoff bounds (Janson, Łuczak, Ruciński, Theorems 2.1 and 2.10) | The same total bound `q n e^{-m/12}` is proved without these citations, through the moment `E[(2/3)^X]` and a counting bound for subsets (`block_prob`, `subset_moment`). |
| Figures 2 and 3; "Further related work"; "Overview" | Informal, not formalized. |

Conventions that affect statements (zero-based queries and blocks, what is
counted, randomness, ambient coordinates) are listed in REVIEW.md, "Assumptions
and conventions".
