module

public import USOsuperpolynomial.Proofs.Degree

/-! Theorem 2 (`thm:main`) from Theorem 3 (`thm:degree`) with `θ = 0`, as in
the paper's proof: the claim for deterministic algorithms (`det_claim`), then
randomized algorithms as distributions over deterministic ones and averaging
over the choice of the USO. -/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal
open Real Filter

section Det

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem outdeg_eq_zero_of_isSink {s : Outmap ι} {x : Vertex ι} (h : IsSink s x) :
    outdeg s x = 0 := by
  unfold outdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp [h i]

/-- If no sink is queried within the first `Q` queries, then the number of
queries until the sink is found is at least `Q`. -/
theorem le_sinkTime {Q : ℝ} {s : Outmap ι} {S : Strategy ι}
    (h : ¬∃ t : ℕ, (t : ℝ) + 1 ≤ Q ∧ ((outdeg s (query S s t) : ℕ) : ℝ) ≤ 1) :
    ENNReal.ofReal Q ≤ ((sinkTime S s : ℕ∞) : ℝ≥0∞) := by
  unfold sinkTime
  rw [ENat.toENNReal_iInf]
  refine le_iInf fun t => ?_
  rw [ENat.toENNReal_iInf]
  refine le_iInf fun ht => ?_
  have hQ : Q ≤ (t : ℝ) + 1 := by
    by_contra hlt
    exact h ⟨t, (not_le.1 hlt).le, by rw [outdeg_eq_zero_of_isSink ht]; simp⟩
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by push_cast; exact hQ)

end Det

/-- The claim in the proof of Theorem 2: for all sufficiently large `n` there
is a distribution on acyclic USOs such that every deterministic algorithm makes
at least `q(1 - exp(-(log n)²))` queries in expectation until it finds the sink,
where `q = exp((log n)²/30)`. -/
theorem det_claim :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ : PMF (Outmap (Fin n)),
      (∀ s ∈ μ.support, IsUSO s ∧ IsAcyclic s) ∧
      ∀ S : Strategy (Fin n),
        ENNReal.ofReal (exp (1 / 30 * (log n) ^ 2) * (1 - exp (-(log n) ^ 2)))
          ≤ Expect μ (fun s => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) := by
  obtain ⟨n₀, h₀⟩ := degree_main 0 le_rfl zero_lt_one
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨μ, hsupp, hprob⟩ := h₀ n hn
  refine ⟨μ, hsupp, fun S => ?_⟩
  have hp := hprob S
  simp only [rpow_zero, sub_zero] at hp
  have hG := prob_compl_ge μ _ (exp (-(log (n : ℝ)) ^ 2)) (exp_pos _).le hp
  calc ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2) * (1 - exp (-(log (n : ℝ)) ^ 2)))
      = ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2)) *
          ENNReal.ofReal (1 - exp (-(log (n : ℝ)) ^ 2)) :=
        ENNReal.ofReal_mul (exp_pos _).le
    _ ≤ ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2)) * Prob μ _ := by gcongr
    _ ≤ _ := markov μ _ _ _ fun s hs => le_sinkTime hs

/-- Theorem 2 (`thm:main`) with the bound `q/2`, `q = exp((log n)²/30)`,
established in the paper's proof. -/
theorem sink_query_main :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (1 / 30 * (log n) ^ 2) / 2)
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) := by
  obtain ⟨n₁, h₁⟩ := det_claim
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_basic 1)
  refine ⟨max n₁ n₂, fun n hn ν => ?_⟩
  obtain ⟨μ, hsupp, hdet⟩ := h₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨hL1, -⟩ := h₂ n (le_trans (le_max_right _ _) hn)
  -- `1 - exp(-(log n)²) > 1/2`
  have hhalf : exp (-(log (n : ℝ)) ^ 2) < 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
    have h2 : (2 : ℝ) < exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    calc exp (-(log (n : ℝ)) ^ 2) ≤ exp (-1) := exp_le_exp.2 (by linarith)
      _ = (exp 1)⁻¹ := exp_neg 1
      _ < 1 / 2 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h2
  have hq := exp_pos (1 / 30 * (log (n : ℝ)) ^ 2)
  have hlt : ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2) / 2) <
      ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2) * (1 - exp (-(log (n : ℝ)) ^ 2))) :=
    (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 (by nlinarith)
  -- a randomized algorithm is a distribution over deterministic ones
  have hrand : ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2) *
        (1 - exp (-(log (n : ℝ)) ^ 2))) ≤
      Expect μ (fun s => Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞))) := by
    rw [expect_comm]
    calc _ = Expect ν (fun _ => ENNReal.ofReal (exp (1 / 30 * (log (n : ℝ)) ^ 2) *
          (1 - exp (-(log (n : ℝ)) ^ 2)))) := (expect_const _ _).symm
      _ ≤ _ := expect_mono fun S => hdet S
  -- averaging over the choice of the USO
  obtain ⟨s, hs, hle⟩ := exists_of_lt_expect μ _ _ (lt_of_lt_of_le hlt hrand)
  exact ⟨s, (hsupp s hs).1, (hsupp s hs).2, hle.le⟩

/-- Theorem 2 (`thm:main`) in the form `exp(Ω(log² n))`. -/
theorem sink_query_omega_main :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ν : PMF (Strategy (Fin n)),
      ∃ s : Outmap (Fin n), IsUSO s ∧ IsAcyclic s ∧
        ENNReal.ofReal (exp (c * (log n) ^ 2))
          ≤ Expect ν (fun S => ((sinkTime S s : ℕ∞) : ℝ≥0∞)) := by
  obtain ⟨n₁, h₁⟩ := sink_query_main
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_basic 8)
  refine ⟨1 / 60, by norm_num, max n₁ n₂, fun n hn ν => ?_⟩
  obtain ⟨s, hu, ha, hle⟩ := h₁ n (le_trans (le_max_left _ _) hn) ν
  obtain ⟨hL8, -⟩ := h₂ n (le_trans (le_max_right _ _) hn)
  refine ⟨s, hu, ha, le_trans (ENNReal.ofReal_le_ofReal ?_) hle⟩
  have h2 : (2 : ℝ) ≤ exp (1 / 60 * (log (n : ℝ)) ^ 2) := by
    have h1 : (1 : ℝ) ≤ 1 / 60 * (log (n : ℝ)) ^ 2 := by nlinarith
    have := add_one_le_exp (1 / 60 * (log (n : ℝ)) ^ 2)
    linarith
  have e : exp (1 / 30 * (log (n : ℝ)) ^ 2) =
      exp (1 / 60 * (log (n : ℝ)) ^ 2) * exp (1 / 60 * (log (n : ℝ)) ^ 2) := by
    rw [← exp_add]; congr 1; ring
  rw [e]
  nlinarith [exp_pos (1 / 60 * (log (n : ℝ)) ^ 2)]

end USOsuperpolynomial
