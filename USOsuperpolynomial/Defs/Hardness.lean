module

public import USOsuperpolynomial.Defs.CertifiedFamily
public import USOsuperpolynomial.Defs.Query
public import USOsuperpolynomial.Defs.Probability

/-!
# Hard distributions
(paper: Section 4 (`sec:amplify`), second paragraph)

## Conventions

* The paper defines a `(q, p, t)`-hard distribution *of dimension `d`* as a
  distribution on `R({1, …, d})`, and uses it for every coordinate set of size
  `d` (Section 5, first paragraph). Here hardness is stated directly for a
  coordinate set `I` inside the ambient type; its dimension is `|I|`.
* The bad event is querying a vertex with **at most** `t` certified outgoing
  edges.
* A query at `x` returns the directions `P.out x` only; the certification is
  hidden from the strategy.
* Hardness is stated for deterministic strategies, as in the paper.
* "Making at most `q` queries" means that only the first `q` queries count.
-/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- `μ` is a `(q, p, t)`-hard distribution on `R(I)`: it is supported on `R(I)`,
and every adaptive strategy has probability at most `p` of querying, among its
first `q` queries, a vertex with at most `t` certified outgoing edges. -/
def IsHard (I : Finset ι) (μ : PMF (CertPair ι)) (q : ℕ) (p t : ℝ) : Prop :=
  (∀ P ∈ μ.support, CFR I P) ∧
  ∀ S : Strategy ι,
    Prob μ (fun P => ∃ k < q, ((P.certCount (query S P.out k) : ℕ) : ℝ) ≤ t) ≤ ENNReal.ofReal p

end USOsuperpolynomial
