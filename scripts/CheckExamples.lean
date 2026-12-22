import USOsuperpolynomial

/-!
Run with `lake env lean scripts/CheckExamples.lean`.

Smoke tests on concrete instances for conventions that are easy to get wrong
(directions, which edges lose certification, indexing of queries). These are
regressions, not proofs of any paper statement.
-/

open USOsuperpolynomial

/-- `110`, `00·` etc. as vertices of the 3-cube; coordinate 1 of the paper is index 0. -/
abbrev vtx (a b c : Bool) : Vertex (Fin 3) := ![a, b, c]

/-- The certified USO of Figure 1 (`fig:certification`): uniform toward `110`, face `x₁ = 1` replaced by
uniform toward `00`, then the edge `x₁ = 1, x₂ = 0` replaced by uniform toward `0`. -/
def fig : CertPair (Fin 3) :=
  ((CertPair.uniform Finset.univ (vtx true true false)).replace {0} (vtx true false false)
      (CertPair.uniform {1, 2} (vtx false false false))).replace {0, 1} (vtx true false false)
    (CertPair.uniform {2} (vtx false false false))

-- 100 is the sink of Figure 1.
#guard ∀ i : Fin 3, fig.out (vtx true false false) i = false
-- The 1-edge at 000 points toward 100 and is certified.
#guard fig.out (vtx false false false) 0 = true && fig.cert (vtx false false false) 0
-- The two 2-edges with x₁ = 0 point toward bit 1 and have lost certification.
#guard fig.out (vtx false false false) 1 = true && !fig.cert (vtx false false false) 1
#guard fig.out (vtx false false true) 1 = true && !fig.cert (vtx false false true) 1
-- Both endpoints of an edge agree on certification.
#guard fig.cert (vtx false true false) 1 = fig.cert (vtx false false false) 1
-- All other edges are certified (10 of the 12 edges; each is seen from 2 endpoints).
#guard (Finset.univ.filter fun p : (Fin 3 → Bool) × Fin 3 => fig.cert p.1 p.2 = true).card = 20
-- The shaded face x₁ = 1 is certified: its boundary edges point in and are certified.
#guard ∀ b c : Bool, fig.cert (vtx true b c) 0 = true ∧ fig.out (vtx true b c) 0 = false
-- Every vertex has a different answer (the outmap of a USO is a bijection).
#guard (Finset.univ.image fun x : Fin 3 → Bool => fig.out x).card = 8
-- Queries are zero-based and the first one does not depend on the orientation.
#guard query (fun h => vtx (h.length == 1) false false) fig.out 0 = vtx false false false
#guard query (fun h => vtx (h.length == 1) false false) fig.out 1 = vtx true false false
