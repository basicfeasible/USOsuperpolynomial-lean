* Audited: the authors' manuscript of 22 December 2026 (SHA-256 of the source
  file `{{SHA}}`).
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
