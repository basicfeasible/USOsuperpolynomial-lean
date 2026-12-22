module

public import USOsuperpolynomial.Defs.Cube

/-!
# The vertex query model
(paper: Section 1, query model of Szabó and Welzl; Section 2; Theorem 2
(`thm:main`), Theorem 3 (`thm:degree`))

## Conventions

* A query at `x` returns `s x`, the directions of all edges incident to `x`.
* A deterministic adaptive *strategy* maps the list of answers received so far
  (in chronological order) to the next query. Earlier queries need not be passed
  along, since they are determined by the earlier answers. A strategy never
  stops; "its first `q` queries" are `query S s 0, …, query S s (q-1)`
  (zero-based).
* The paper's "deterministic algorithm" is a `Strategy`. A randomized algorithm
  is a probability mass function over strategies (see `Defs/Probability.lean`),
  as in the proof of Theorem 2.
* Counts take values in `ℕ∞`; `⊤` means "never".
-/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

/-- The answer to one query: for each coordinate, whether that edge is outgoing. -/
abbrev Answer (ι : Type*) := ι → Bool

/-- A deterministic adaptive strategy: next query from the answers so far. -/
abbrev Strategy (ι : Type*) := List (Answer ι) → Vertex ι

/-- The answers to the first `t` queries of `S` on the orientation `s`. -/
def answers (S : Strategy ι) (s : Outmap ι) : ℕ → List (Answer ι)
  | 0 => []
  | t + 1 => answers S s t ++ [s (S (answers S s t))]

/-- The query number `t` (zero-based) made by `S` on the orientation `s`. -/
def query (S : Strategy ι) (s : Outmap ι) (t : ℕ) : Vertex ι := S (answers S s t)

/-- Number of queries a strategy needs until it queries the sink, counting the
sink query itself; `⊤` if it never queries a sink. -/
noncomputable def sinkTime (S : Strategy ι) (s : Outmap ι) : ℕ∞ :=
  ⨅ t ∈ {t : ℕ | IsSink s (query S s t)}, ((t + 1 : ℕ) : ℕ∞)

end USOsuperpolynomial
