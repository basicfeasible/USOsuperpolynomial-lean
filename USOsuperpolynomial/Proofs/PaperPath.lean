module

public import USOsuperpolynomial.Proofs.Sink

/-!
# The paper's proof structure

The headline theorem is assembled the way the paper does it.

* `theorem2`: Section 1, "Proof of Theorem 2 from Theorem 3". With `θ = 0`, the
  claim for deterministic algorithms (`det_claim`: Theorem 3 `degree_main`, the
  Markov bound `markov` and `le_sinkTime`), then randomized algorithms as
  distributions over deterministic ones (`expect_comm`) and averaging over the
  USO (`exists_of_lt_expect`); this gives `sink_query_main`, and
  `sink_query_omega_main` is its `exp(Ω(log² n))` form.
* `theorem3`: Section 4, "Proof of Theorem 3 from Proposition 7". Induction over
  the iterations (`hard_levels`: base case `base_hard`, inductive step
  Proposition 7 `amplify_samp`), then the estimates `budget`, `cutoff_gt`,
  `prob_final`.
* `proposition7`: Section 5.3, "Proof of Proposition 7". The hard distribution
  is that of the certified USO assigned to the root (`samp`); Lemma 12
  (`Tree.route_short`) and Lemma 13 (`deep_query`).
* Lemma 12 (`Tree.route_short`, `Tree.route_tree`): induction on the depth with
  Lemma 11 at the parent (`Tree.next_cert` uses `Tree.node_close`), and
  Lemma 11, statement 1 (`Tree.node_far`) at the last node of the route.
* Lemma 11 (`Tree.node_far`, `Tree.node_close`): from the invariant of the
  replacement loop (`nodePair_far`, `nodePair_close`) and counting. Its last two
  sentences (`Tree.route_answer`, `Tree.route_answer_node`): statement 2 along
  the route, statement 1 or the leaf rule at its last node
  (`Tree.out_eq_of_sameChoices`).
* Lemma 13 (`deep_query`): `claim` is an induction on the remaining depth; its
  step `claim_node` combines the bound `root_fail` on the failure event at a
  node (hardness of the distribution of line 4 and the concentration bound
  `block_prob`) with `node_step` (answers as in the sample of line 4,
  `node_sum`; the derived player `node_sim`; the induction hypothesis for one
  child at a time, `kappa_coord`; the potential inequality `W_sum`). This
  differs from the paper's presentation, which takes a union bound over the
  first `1 + mn` visited nodes.
* Observation 9 (`Tree.pair_cfr`), Lemma 6 (`place_faces_strong`: single face
  `placed_single`, then the faces in order) and Observation 5 (`CFR.extend`).
-/

@[expose] public section

namespace USOsuperpolynomial.PaperPath

open scoped ENNReal
open Real

/-- Theorem 3 (`thm:degree`). -/
theorem theorem3 (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ : PMF (Outmap (Fin n)),
      (∀ s ∈ μ.support, IsUSO s ∧ IsAcyclic s) ∧
      ∀ S : Strategy (Fin n),
        Prob μ (fun s => ∃ t : ℕ, (t : ℝ) + 1 ≤ exp ((1 - θ) / 30 * (log n) ^ 2) ∧
            ((outdeg s (query S s t) : ℕ) : ℝ) ≤ (n : ℝ) ^ θ)
          ≤ ENNReal.ofReal (exp (-(log n) ^ 2)) :=
  degree_main θ hθ0 hθ1

/-- Theorem 2 (`thm:main`), from Theorem 3. -/
theorem theorem2 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (c * (log n) ^ 2))
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) :=
  sink_query_omega_main

/-- Proposition 7 (`lem:amplify`), from Lemmas 12 and 13. -/
theorem proposition7 {ι : Type} [DecidableEq ι] [Fintype ι] (p : Params) (hp : p.Good)
    (q : ℕ) (pr : ℝ) (hpr : (q : ℝ) * p.n * Real.exp (-((p.m : ℝ) / 12)) ≤ pr)
    (H : Finset ι → PMF (CertPair ι))
    (hH : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ p.n →
      IsHard I (H I) q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (I : Finset ι) (hIn : I.card ≤ p.n) :
    IsHard I (samp p H p.m I) (p.m * q) ((p.n : ℝ) ^ 2 * pr)
      (p.a * I.card / 8 - 2 * Real.sqrt p.n) :=
  amplify_samp p hp q pr hpr H hH I hIn

end USOsuperpolynomial.PaperPath
