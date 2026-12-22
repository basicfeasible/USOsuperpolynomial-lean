module

public import USOsuperpolynomial.Defs.Construction

/-! Numerical estimates for the proof of Theorem 3 (Section 4): everything that
the paper asserts "for sufficiently large `n`". -/

@[expose] public section

namespace USOsuperpolynomial

open Real Filter Topology

/-- The number of iterations `j = ⌈(1-θ) log n / 6⌉` in the proof of Theorem 3. -/
noncomputable def levels (θ : ℝ) (n : ℕ) : ℕ := ⌈(1 - θ) * log (n : ℝ) / 6⌉₊

theorem ev_basic (T : ℝ) : ∀ᶠ n : ℕ in atTop,
    T ≤ log (n : ℝ) ∧ 64 * (log (n : ℝ)) ^ 2 + 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, T ≤ log x := tendsto_log_atTop.eventually_ge_atTop T
  have h2 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 4
  have h3 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 4) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1 / 128 by norm_num)
  have h4 : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  refine (tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and (h3.and h4)))).mono ?_
  rintro n ⟨a, b, c, d⟩
  refine ⟨a, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (rpow_pos_of_pos d _)] at c
  linarith

theorem ev_cutoff (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ θ < (n : ℝ) ^ ((13 + 7 * θ) / 20) / 32 - 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hb1 : 0 < (13 + 7 * θ) / 20 - θ := by linarith
  have hb2 : 0 < (13 + 7 * θ) / 20 - 1 / 2 := by linarith
  have t1 := (tendsto_rpow_neg_atTop hb1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 128 by norm_num))
  have t2 := (tendsto_rpow_neg_atTop hb2).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 128 by norm_num))
  refine (tendsto_natCast_atTop_atTop.eventually
    (t1.and (t2.and (eventually_gt_atTop (0 : ℝ))))).mono ?_
  rintro n ⟨a, b, c⟩
  have e1 : (n : ℝ) ^ θ =
      (n : ℝ) ^ ((13 + 7 * θ) / 20) * (n : ℝ) ^ (-((13 + 7 * θ) / 20 - θ)) := by
    rw [← rpow_add c]; congr 1; ring
  have e2 : (n : ℝ) ^ (1 / 2 : ℝ) =
      (n : ℝ) ^ ((13 + 7 * θ) / 20) * (n : ℝ) ^ (-((13 + 7 * θ) / 20 - 1 / 2)) := by
    rw [← rpow_add c]; congr 1; ring
  have hp : 0 < (n : ℝ) ^ ((13 + 7 * θ) / 20) := rpow_pos_of_pos c _
  rw [e1, e2]
  nlinarith

theorem quarterRoot_le (n : ℕ) : (quarterRoot n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) _)

theorem quarterRoot_gt (n : ℕ) : (n : ℝ) ^ (1 / 4 : ℝ) - 1 < quarterRoot n :=
  Nat.sub_one_lt_floor _

theorem quarterRoot_sq_le (n : ℕ) : (quarterRoot n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h := quarterRoot_le n
  have h0 : (0 : ℝ) ≤ quarterRoot n := Nat.cast_nonneg _
  calc (quarterRoot n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem quarterRoot_le_self {n : ℕ} (hn : 1 ≤ n) : quarterRoot n ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
    rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [rpow_one] at this
  exact_mod_cast (quarterRoot_le n).trans this

theorem one_le_quarterRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ quarterRoot n := by
  unfold quarterRoot
  refine Nat.le_floor ?_
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem quarterRoot_sq_le_sqrt (n : ℕ) : (quarterRoot n : ℝ) ^ 2 ≤ Real.sqrt n := by
  rw [Real.sqrt_eq_rpow]
  exact quarterRoot_sq_le n

theorem quarterRoot_pow_four_le (n : ℕ) : quarterRoot n ^ 4 ≤ n := by
  have h := quarterRoot_le n
  have h0 : (0 : ℝ) ≤ quarterRoot n := Nat.cast_nonneg _
  have : (quarterRoot n : ℝ) ^ 4 ≤ n := by
    calc (quarterRoot n : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ h0 h 4
      _ = n := by
        rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num
  exact_mod_cast this

theorem log_eight : log (8 : ℝ) = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num

/-- `m ≥ n^{1/5}` for sufficiently large `n`. -/
theorem ev_fifth : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 5 : ℝ) ≤ quarterRoot n := by
  have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (1 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  refine (tendsto_natCast_atTop_atTop.eventually (h2.and (eventually_ge_atTop (1 : ℝ)))).mono ?_
  rintro n ⟨a, b⟩
  have hpos : (0 : ℝ) < n := by linarith
  have h5 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := one_le_rpow b (by norm_num)
  have e : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← rpow_add hpos]; norm_num
  have := quarterRoot_gt n
  nlinarith

theorem levels_ge {θ : ℝ} (n : ℕ) : (1 - θ) * log (n : ℝ) / 6 ≤ (levels θ n : ℝ) :=
  Nat.le_ceil _

theorem levels_lt {θ : ℝ} (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (levels θ n : ℝ) < (1 - θ) * log (n : ℝ) / 6 + 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ log (n : ℝ) := log_nonneg hn1
  exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) hL) (by norm_num))

/-- `8^j ≤ 8 n^{7(1-θ)/20}`, using `log 8 < 3` in the form `log 8 / 6 ≤ 7/20`. -/
theorem eight_pow_levels_le {θ : ℝ} (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (8 : ℝ) ^ (levels θ n) ≤ 8 * (n : ℝ) ^ (7 * (1 - θ) / 20) := by
  have hl8 : 0 < log (8 : ℝ) := log_pos (by norm_num)
  have hl8' : log (8 : ℝ) ≤ 21 / 10 := by
    rw [log_eight]; have := Real.log_two_lt_d9; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ log (n : ℝ) := log_nonneg hn1
  have hk := (levels_lt h1 hn).le
  have hnpos : (0 : ℝ) < n := by linarith
  have e8 : (8 : ℝ) = exp (log 8) := (exp_log (by norm_num)).symm
  have hθ : 0 ≤ (1 - θ) * log (n : ℝ) := mul_nonneg (by linarith) hL
  calc (8 : ℝ) ^ (levels θ n) = exp (log 8 * (levels θ n : ℝ)) := by
        rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 8)]
    _ ≤ exp (log 8 + log (n : ℝ) * (7 * (1 - θ) / 20)) := by
        apply exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hk hl8.le
        nlinarith [mul_le_mul_of_nonneg_right hl8' hθ]
    _ = 8 * (n : ℝ) ^ (7 * (1 - θ) / 20) := by
        rw [exp_add, ← e8, rpow_def_of_pos hnpos]

/-- The threshold after `j` iterations exceeds `n^θ`. -/
theorem cutoff_gt {θ : ℝ} (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hc : (n : ℝ) ^ θ < (n : ℝ) ^ ((13 + 7 * θ) / 20) / 32 - 2 * (n : ℝ) ^ (1 / 2 : ℝ)) :
    (n : ℝ) ^ θ < 1 / (4 * 8 ^ (levels θ n)) * n - 2 * Real.sqrt n := by
  have h8 := eight_pow_levels_le h1 hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (7 * (1 - θ) / 20) := rpow_pos_of_pos hnpos _
  have h8pos : (0 : ℝ) < 8 ^ (levels θ n) := by positivity
  have e : (n : ℝ) ^ ((13 + 7 * θ) / 20) = n / (n : ℝ) ^ (7 * (1 - θ) / 20) := by
    rw [eq_div_iff hp.ne', ← rpow_add hnpos]
    conv_rhs => rw [← rpow_one (n : ℝ)]
    congr 1; ring
  have h2 : (n : ℝ) / (8 * (n : ℝ) ^ (7 * (1 - θ) / 20)) ≤ n / 8 ^ (levels θ n) :=
    div_le_div_of_nonneg_left hnpos.le h8pos h8
  have e2 : 1 / (4 * 8 ^ (levels θ n)) * (n : ℝ) = (n / 8 ^ (levels θ n)) / 4 := by
    field_simp
  have e3 : (n : ℝ) / (8 * (n : ℝ) ^ (7 * (1 - θ) / 20)) =
      (n / (n : ℝ) ^ (7 * (1 - θ) / 20)) / 8 := by
    field_simp
  rw [e2, Real.sqrt_eq_rpow]
  rw [e] at hc
  rw [e3] at h2
  linarith

theorem levels_le_log {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hL2 : 2 ≤ log (n : ℝ)) : (levels θ n : ℝ) ≤ log (n : ℝ) := by
  have := levels_lt h1 hn
  nlinarith

/-- The final failure probability `n^{2j} p₀` is at most `exp(-(log n)²)`. -/
theorem prob_final {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hL2 : 2 ≤ log (n : ℝ))
    (hR : 64 * (log (n : ℝ)) ^ 2 + 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    (n : ℝ) ^ (2 * levels θ n) * ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12))) ≤
      exp (-(log (n : ℝ)) ^ 2) := by
  have hm := quarterRoot_gt n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ log (n : ℝ) := by linarith
  have hk := levels_le_log h0 h1 hn hL2
  have hk0 : (0 : ℝ) ≤ levels θ n := Nat.cast_nonneg _
  have e : (n : ℝ) ^ (2 * levels θ n) = exp (log (n : ℝ) * (2 * (levels θ n : ℝ))) := by
    rw [← rpow_natCast, rpow_def_of_pos hnpos]; push_cast; ring_nf
  have e' : (n : ℝ) = exp (log (n : ℝ)) := (exp_log hnpos).symm
  rw [e]
  conv_lhs => rw [e']
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.2
  rw [log_exp]
  nlinarith [mul_le_mul_of_nonneg_left hk hL]

/-- The budget: `exp((1-θ)/30 · (log n)²) ≤ m^j`, using `m ≥ n^{1/5}`. -/
theorem budget {θ : ℝ} (h1 : θ < 1) {n : ℕ} (hn : 1 ≤ n)
    (h5 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ quarterRoot n) :
    exp ((1 - θ) / 30 * (log (n : ℝ)) ^ 2) ≤ (quarterRoot n : ℝ) ^ (levels θ n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ log (n : ℝ) := log_nonneg hn1
  have hj := levels_ge (θ := θ) n
  calc exp ((1 - θ) / 30 * (log (n : ℝ)) ^ 2)
      ≤ exp (log (n : ℝ) * (1 / 5) * (levels θ n : ℝ)) := by
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left hj hL]
    _ = ((n : ℝ) ^ (1 / 5 : ℝ)) ^ (levels θ n) := by
        rw [← rpow_natCast, ← rpow_mul hnpos.le, rpow_def_of_pos hnpos]
        congr 1; ring
    _ ≤ (quarterRoot n : ℝ) ^ (levels θ n) :=
        pow_le_pow_left₀ (rpow_nonneg hnpos.le _) h5 _

end USOsuperpolynomial
