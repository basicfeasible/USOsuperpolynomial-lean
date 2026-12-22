# USOsuperpolynomial

Lean 4 verification accompanying the manuscript *Finding the sink of an acyclic
unique sink orientation takes superpolynomial time* by Júlia Baligács, Yann
Disser and Nils Mosis. Citation data: [`CITATION.cff`](CITATION.cff).

## Verification status

**Theorem 2 (every randomized algorithm needs `exp(Ω(log² n))` queries in
expectation on some acyclic USO) and Theorem 3 have machine-checked proofs with
no unproved hypotheses. All numbered statements of the manuscript are covered:
Definition 4, Observations 5 and 9, Lemmas 6, 11, 12 and 13, and
Proposition 7. The proofs follow the manuscript, with two exceptions inside
the proof of Lemma 13: the union bound over visited nodes is organized as an
induction on the depth, and the concentration bound is proved directly instead
of by the two cited Chernoff bounds. Both give the bound stated in the
manuscript.**

* Reviewer guide: [`docs/REVIEW.md`](docs/REVIEW.md)
* Statement-by-statement coverage: [`docs/COVERAGE.md`](docs/COVERAGE.md)

## Start here

1. The headline statement is
   [`USOsuperpolynomial/PaperMainTheorem.lean`](USOsuperpolynomial/PaperMainTheorem.lean).
   To read it you need three definition files ({{DEFS3}} lines):
   [`Defs/Cube.lean`](USOsuperpolynomial/Defs/Cube.lean),
   [`Defs/Query.lean`](USOsuperpolynomial/Defs/Query.lean) and
   [`Defs/Probability.lean`](USOsuperpolynomial/Defs/Probability.lean).
2. [`USOsuperpolynomial/Proofs/PaperPath.lean`](USOsuperpolynomial/Proofs/PaperPath.lean)
   shows how Theorem 2 is assembled from Theorem 3, Proposition 7 and the
   numbered lemmas.
3. [`USOsuperpolynomial/MainResults.lean`](USOsuperpolynomial/MainResults.lean) is the
   catalog: one documented theorem per numbered statement. The paper-to-Lean
   map is in [`docs/REVIEW.md`](docs/REVIEW.md).

Lean checks that the theorems follow from the definitions. Whether the
definitions and statements say what the paper says is a matter of human review;
the documents above are written to make that review short.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), then

```sh
lake exe cache get
sh scripts/check.sh
```

`check.sh` builds the library, checks that the sources contain no `sorry`,
audits every declaration of the project for axioms, checks that the documented
proof structure is the one used in the proof terms and that the statement of
Theorem 2 depends only on the three definition files named above, and runs a
few concrete examples (Figure 1 of the paper). The only axioms permitted are
`propext`, `Classical.choice` and `Quot.sound`. The Lean toolchain
(`lean-toolchain`) and Mathlib (`lake-manifest.json`) are pinned.

Licence: Apache-2.0 ([`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt)). The
manuscript is not distributed in this repository.
