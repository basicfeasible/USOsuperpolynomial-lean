module

public import Mathlib

/-!
# Discrete probability
(paper: used in Theorem 2 (`thm:main`), Theorem 3 (`thm:degree`) and the
definition of hard distributions in Section 4)

## Conventions

* All distributions are Mathlib probability mass functions `PMF α` (countably
  supported). Probabilities and expectations take values in `ℝ≥0∞`.
* "The orientation and the independent randomness of the strategy" is the
  product distribution `indep μ ν`.
-/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal

variable {α β : Type*}

/-- Probability of the event `E` under `μ`. -/
noncomputable def Prob (μ : PMF α) (E : α → Prop) : ℝ≥0∞ := μ.toOuterMeasure {a | E a}

/-- Expectation of `f` under `μ`. -/
noncomputable def Expect (μ : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ a * f a

/-- The joint distribution of independent samples from `μ` and `ν`. -/
noncomputable def indep (μ : PMF α) (ν : PMF β) : PMF (α × β) :=
  μ.bind fun a => ν.map fun b => (a, b)

end USOsuperpolynomial
