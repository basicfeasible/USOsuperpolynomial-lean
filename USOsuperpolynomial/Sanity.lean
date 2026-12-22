module

public import USOsuperpolynomial.MainResults

/-!
# Non-vacuity examples

Small instances showing that the hypotheses used in the catalog can be
satisfied. These are examples, not part of any proof.

Not covered here: no outcome of the construction with a non-leaf root is
exhibited (this needs `n ≥ 64`).
-/

@[expose] public section

namespace USOsuperpolynomial.Sanity

/-- The family is inhabited on every coordinate set, and its members are acyclic
USOs: the uniform orientation of the 3-cube toward `110`. -/
example : IsUSO (CertPair.uniform (Finset.univ : Finset (Fin 3)) ![true, true, false]).out ∧
    IsAcyclic (CertPair.uniform (Finset.univ : Finset (Fin 3)) ![true, true, false]).out :=
  ⟨(isUSOOn_univ _).1 (cfr_isUSOOn (CFR.uniform _ _)), cfr_acyclic (CFR.uniform _ _)⟩

/-- The replacement rule applies to a nontrivial face (first step of the example
of Figure 1): in the uniform orientation toward `110`, the face `x₁ = 1` is
certified and may be replaced by the uniform orientation toward `00` on the
other two coordinates. -/
example : CFR (Finset.univ : Finset (Fin 3))
    ((CertPair.uniform Finset.univ ![true, true, false]).replace {0} ![true, true, false]
      (CertPair.uniform (Finset.univ \ {0}) ![false, false, false])) := by
  refine CFR.replace _ (Finset.subset_univ _) (CFR.uniform _ _) ?_ (CFR.uniform _ _)
  intro x hx i hi
  obtain rfl : i = 0 := by simpa using hi
  have := hx 0 (by simp)
  simp [CertPair.uniform, this]

/-- The hypotheses of Lemma 6 are satisfiable with a nonempty list of faces. -/
example : ∃ P' : CertPair (Fin 3), CFR Finset.univ P' ∧
    P'.CertifiedFace {0, 1} ![false, false, true] :=
  let ⟨P', h1, h2, _⟩ := place_faces (CFR.uniform (Finset.univ : Finset (Fin 3))
    ![true, true, false]) ![false, false, true] [{0, 1}] (by simp)
  ⟨P', h1, (h2 _ (by simp)).1⟩

/-- Valid outcomes of the construction exist: for `n = 3` and `a = 1`, a root
on three coordinates is a leaf, since `3 < 8√3`. -/
example : (Tree.leaf (fun _ : Fin 3 => false)).Valid ⟨3, 1⟩ Finset.univ 0 := by
  rw [Tree.Valid]
  right
  have h : (1 : ℝ) ≤ Real.sqrt (3 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  simp only [Finset.card_univ, Fintype.card_fin, div_one]
  push_cast
  linarith

/-- The hypotheses of Proposition 7 are satisfiable: its premise holds with the
distributions of the base case of the proof of Theorem 3 (`a = 1/4`, `q = 1`,
`p = n e^{-m/12}`), for which the side condition `q n e^{-m/12} ≤ p` is an
equality. -/
example {ι : Type} [DecidableEq ι] [Fintype ι] (n : ℕ) (hn : 1 ≤ n) (I : Finset ι) :
    ∃ μ : PMF (CertPair ι),
      IsHard I μ 1 ((n : ℝ) * Real.exp (-((quarterRoot n : ℝ) / 12)))
        (1 / 4 * I.card - 2 * Real.sqrt n) :=
  ⟨_, base_hard I n hn⟩

end USOsuperpolynomial.Sanity
