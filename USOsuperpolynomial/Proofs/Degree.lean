module

public import USOsuperpolynomial.Proofs.Base
public import USOsuperpolynomial.Proofs.Estimates
public import USOsuperpolynomial.Proofs.Amplify

/-! Theorem 3 (`thm:degree`) from Proposition 7 (`amplify_samp`), as in
Section 4: the induction over the iterations and the final estimates. -/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal
open Real Filter

theorem certCount_le_outdeg {ι : Type*} [DecidableEq ι] [Fintype ι] (P : CertPair ι)
    (x : Vertex ι) : P.certCount x ≤ outdeg P.out x := by
  unfold CertPair.certCount outdeg
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The hard distributions of the proof of Theorem 3: iteration `0` is the
uniform USO toward a uniformly random vertex, and iteration `j + 1` is the
distribution constructed in Section 5 (`samp`) with `a = 1/(4·8^j)` and the
distributions of iteration `j` on line 4 of Algorithm 1. -/
noncomputable def Sample (n : ℕ) : ℕ → Finset ι → PMF (CertPair ι)
  | 0, I => (unif (Vertex ι)).map (CertPair.uniform I)
  | j + 1, I => samp ⟨n, 1 / (4 * 8 ^ j)⟩ (Sample n j) (quarterRoot n) I

/-- The claim in the proof of Theorem 3: for every `j` and every coordinate set
of size `1 ≤ d ≤ n` there is an `(m^j, n^{2j} p₀, d/(4·8^j) - 2√n)`-hard
distribution, where `p₀ = n e^{-m/12}`. (The paper restricts to `j ≤ log n` to
have `n^{2j} p₀ < 1`; this is not needed here.) -/
theorem hard_levels (n : ℕ) (hn3 : 3 ≤ n) :
    ∀ j : ℕ, ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      IsHard I (Sample n j I) (quarterRoot n ^ j)
        ((n : ℝ) ^ (2 * j) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12))))
        (1 / (4 * 8 ^ j) * (I.card : ℝ) - 2 * Real.sqrt n) := by
  intro j
  induction j with
  | zero =>
    intro I _ _
    have := base_hard I n (by omega)
    simpa [Sample] using this
  | succ j ih =>
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hgood : (⟨n, 1 / (4 * 8 ^ j)⟩ : Params).Good := by
      refine ⟨hn3, by positivity, ?_, ⟨4 * 8 ^ j, by push_cast; field_simp⟩⟩
      change (1 : ℝ) / (4 * 8 ^ j) ≤ 1
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
      linarith
    have hmn : (quarterRoot n : ℝ) ≤ n := by exact_mod_cast quarterRoot_le_self (by omega)
    have hq : ((quarterRoot n ^ j : ℕ) : ℝ) * n * exp (-((quarterRoot n : ℝ) / 12)) ≤
        (n : ℝ) ^ (2 * j) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12))) := by
      have h1 : ((quarterRoot n ^ j : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * j) := by
        push_cast
        calc (quarterRoot n : ℝ) ^ j ≤ (n : ℝ) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hmn j
          _ ≤ (n : ℝ) ^ (2 * j) := pow_le_pow_right₀ hn1 (by omega)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    intro I h1 h2
    have hμ := amplify_samp ⟨n, 1 / (4 * 8 ^ j)⟩ hgood (quarterRoot n ^ j)
      ((n : ℝ) ^ (2 * j) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12)))) hq (Sample n j) ih I h2
    have e1 : quarterRoot n ^ (j + 1) = quarterRoot n * quarterRoot n ^ j := by ring
    have e2 : (n : ℝ) ^ (2 * (j + 1)) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12))) =
        (n : ℝ) ^ 2 * ((n : ℝ) ^ (2 * j) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12)))) := by
      ring
    have e3 : 1 / (4 * 8 ^ (j + 1)) * (I.card : ℝ) - 2 * Real.sqrt n =
        1 / (4 * 8 ^ j) * (I.card : ℝ) / 8 - 2 * Real.sqrt n := by
      field_simp; ring
    rw [e1, e2, e3]
    exact hμ

/-- Theorem 3 (`thm:degree`). -/
theorem degree_main (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ : PMF (Outmap (Fin n)),
      (∀ s ∈ μ.support, IsUSO s ∧ IsAcyclic s) ∧
      ∀ S : Strategy (Fin n),
        Prob μ (fun s => ∃ t : ℕ, (t : ℝ) + 1 ≤ exp ((1 - θ) / 30 * (log n) ^ 2) ∧
            ((outdeg s (query S s t) : ℕ) : ℝ) ≤ (n : ℝ) ^ θ)
          ≤ ENNReal.ofReal (exp (-(log n) ^ 2)) := by
  have hev := ((ev_basic 2).and
    ((ev_cutoff θ hθ0 hθ1).and (ev_fifth.and (eventually_ge_atTop 3))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨hL2, hR⟩, hcut, h5, hn3⟩ := hn₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hhard := hard_levels n hn3 (levels θ n) (Finset.univ : Finset (Fin n))
    (by rw [hcard]; exact hn1) (by rw [hcard])
  obtain ⟨hsupp, hprob⟩ := hhard
  refine ⟨(Sample n (levels θ n) Finset.univ).map CertPair.out, ?_, fun S => ?_⟩
  · intro s hs
    obtain ⟨P, hP, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
    have g := (hsupp P hP).good
    exact ⟨(isUSOOn_univ_iff _).1 g.isUSOOn, g.acyclic⟩
  · rw [prob_map]
    have hc := cutoff_gt hθ1 hn1 hcut
    have hb := budget hθ1 hn1 h5
    refine (prob_mono ?_).trans ((hprob S).trans (ENNReal.ofReal_le_ofReal
      (prob_final hθ0 hθ1 hn1 hL2 hR)))
    rintro P ⟨t, ht, hle⟩
    refine ⟨t, ?_, ?_⟩
    · have : (t : ℝ) + 1 ≤ ((quarterRoot n ^ levels θ n : ℕ) : ℝ) := by
        push_cast; exact ht.trans hb
      have : t + 1 ≤ quarterRoot n ^ levels θ n := by exact_mod_cast this
      omega
    · have h1 : ((P.certCount (query S P.out t) : ℕ) : ℝ) ≤
          ((outdeg P.out (query S P.out t) : ℕ) : ℝ) := by
        exact_mod_cast certCount_le_outdeg P _
      rw [hcard]
      linarith

end USOsuperpolynomial
