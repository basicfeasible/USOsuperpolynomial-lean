module

public import USOsuperpolynomial.Proofs.PaperPath

/-!
# Theorem 2 (`thm:main`)

The headline theorem of *Finding the sink of an acyclic unique sink orientation
takes superpolynomial time*, as one statement.

**Status.** Proved without hypotheses. `exp(Ω(log² n))` is rendered as: there is
a constant `c > 0` such that the bound `exp(c (log n)²)` holds for all
sufficiently large `n`. The explicit bound of the paper's proof,
`exp((log n)²/30)/2`, is `MainResults.sink_query`.

To read the statement you need

* `Defs/Cube.lean` (vertices, outmaps, `IsUSO`, `IsAcyclic`, `IsSink`),
* `Defs/Query.lean` (`Strategy`, `query`, `sinkTime`),
* `Defs/Probability.lean` (`Expect`).
-/

@[expose] public section

namespace USOsuperpolynomial.Paper

open scoped ENNReal
open Real

/-- **Theorem 2** (`thm:main`). There are `c > 0` and `n₀` such that for all
`n ≥ n₀` and every randomized algorithm for finding the sink of a USO (a
probability distribution `ν` over deterministic adaptive query strategies) there
is an acyclic USO `s` of the `n`-cube on which the expected number of queries up
to and including the first query of the sink is at least `exp(c (log n)²)`. -/
theorem main_theorem :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (c * (log n) ^ 2))
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) :=
  PaperPath.theorem2

end USOsuperpolynomial.Paper
