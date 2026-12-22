module

public import USOsuperpolynomial.Proofs.Prob
public import USOsuperpolynomial.Proofs.Family
public import USOsuperpolynomial.Defs.Hardness
public import USOsuperpolynomial.Proofs.Estimates

/-! Base case of the induction in the proof of Theorem 3 (Section 4): the
uniform USO toward a uniformly random vertex, with every edge certified, is
`(1, p₀, d/4 - 2√n)`-hard, where `p₀ = n e^{-m/12}`. The Chernoff bound
`Pr[X ≤ d/4] ≤ e^{-d/16}` for the binomial number `X` of certified outgoing
edges is proved by counting (`base_count`, `base_const`). -/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal
open Real

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- `2^{1/4} · 3/4 ≤ e^{-1/16}`. -/
theorem base_const : (2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4) ≤ exp (-(1 / 16)) := by
  have hy : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (exp_pos _).le ?_
  have e1 : ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4)) ^ 4 = 81 / 128 := by
    rw [mul_pow, ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have e2 : (exp (-(1 / 16))) ^ 4 = exp (-(1 / 4)) := by
    rw [← exp_nat_mul]; congr 1; norm_num
  rw [e1, e2]
  have := add_one_le_exp (-(1 / 4 : ℝ))
  linarith

/-- The counting form of the Chernoff bound for the first query. -/
theorem base_count (I : Finset ι) (x₀ : Vertex ι) (t : ℝ) :
    ((Finset.univ.filter fun v : Vertex ι =>
        (((CertPair.uniform I v).certCount x₀ : ℕ) : ℝ) ≤ t).card : ℝ)
      ≤ (2 : ℝ) ^ t * (3 / 4) ^ I.card * Fintype.card (Vertex ι) := by
  classical
  let f : ι → Bool → ℝ := fun i b =>
    if (CertPair.uniform I (fun _ => b)).out x₀ i = true ∧
        (CertPair.uniform I (fun _ => b)).cert x₀ i = true then 1 / 2 else 1
  have hpow : ∀ v : Vertex ι, (1 / 2 : ℝ) ^ ((CertPair.uniform I v).certCount x₀) =
      ∏ i, f i (v i) := by
    intro v
    unfold CertPair.certCount
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, CertPair.uniform]
    split_ifs <;> rfl
  have hsum : ∀ i, ∑ b, f i b = 2 * (if i ∈ I then (3 / 4 : ℝ) else 1) := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ I
    · cases hx : x₀ i <;> simp [f, CertPair.uniform, hi, hx] <;> norm_num
    · simp [f, CertPair.uniform, hi]; norm_num
  have htotal : ∑ v : Vertex ι, (1 / 2 : ℝ) ^ ((CertPair.uniform I v).certCount x₀) =
      (3 / 4) ^ I.card * Fintype.card (Vertex ι) := by
    simp_rw [hpow]
    rw [← Fintype.prod_sum]
    simp_rw [hsum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, Finset.card_univ]
    have : (Fintype.card (Vertex ι) : ℝ) = 2 ^ Fintype.card ι := by
      simp [Vertex]
    rw [this]; ring
  calc ((Finset.univ.filter fun v : Vertex ι =>
        (((CertPair.uniform I v).certCount x₀ : ℕ) : ℝ) ≤ t).card : ℝ)
      = ∑ v : Vertex ι, (if (((CertPair.uniform I v).certCount x₀ : ℕ) : ℝ) ≤ t
          then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ v : Vertex ι, (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ ((CertPair.uniform I v).certCount x₀) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h
        · have e : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ ((CertPair.uniform I v).certCount x₀) =
              (2 : ℝ) ^ (t - ((CertPair.uniform I v).certCount x₀ : ℝ)) := by
            rw [rpow_sub (by norm_num), rpow_natCast, one_div, inv_pow, div_eq_mul_inv]
          rw [e]
          exact one_le_rpow (by norm_num) (by linarith)
        · positivity
    _ = _ := by rw [← Finset.mul_sum, htotal]; ring

/-- Base case (`j = 0`): `(1, n e^{-m/12}, d/4 - 2√n)`-hardness of the uniform
USO toward a uniformly random vertex. As in the paper: if `d ≥ 8√n`, the
Chernoff bound gives `e^{-d/16} ≤ p₀`; otherwise the threshold is negative. -/
theorem base_hard (I : Finset ι) (n : ℕ) (hn : 1 ≤ n) :
    IsHard I ((unif (Vertex ι)).map (CertPair.uniform I)) 1
      ((n : ℝ) * exp (-((quarterRoot n : ℝ) / 12)))
      (1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n) := by
  classical
  refine ⟨fun P hP => ?_, fun S => ?_⟩
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hP
    exact CFR.uniform I v
  · rw [prob_map]
    have hmono : Prob (unif (Vertex ι)) (fun v => ∃ k < 1,
          (((CertPair.uniform I v).certCount (query S (CertPair.uniform I v).out k) : ℕ) : ℝ)
            ≤ 1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n) ≤
        Prob (unif (Vertex ι)) (fun v => (((CertPair.uniform I v).certCount (S []) : ℕ) : ℝ)
            ≤ 1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n) := by
      refine prob_mono ?_
      rintro v ⟨k, hk, h⟩
      obtain rfl : k = 0 := by omega
      exact h
    refine hmono.trans ?_
    by_cases ht : 1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n < 0
    · refine (prob_mono (F := fun _ => False) ?_).trans (by rw [prob_false]; exact zero_le)
      intro v h
      have : (0 : ℝ) ≤ (((CertPair.uniform I v).certCount (S []) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [not_lt] at ht
      have hs0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm1 : (1 : ℝ) ≤ quarterRoot n := by exact_mod_cast one_le_quarterRoot hn
      have hmsq := quarterRoot_sq_le_sqrt n
      have hd : (quarterRoot n : ℝ) / 12 ≤ (I.card : ℝ) / 16 := by nlinarith
      have hexp0 : 0 ≤ exp (-((quarterRoot n : ℝ) / 12)) := (exp_pos _).le
      refine (prob_unif_le _ ((2 : ℝ) ^ (1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n) *
        (3 / 4) ^ I.card) (by positivity) (base_count I (S []) _)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc (2 : ℝ) ^ (1 / 4 * (I.card : ℝ) - 2 * Real.sqrt n) * (3 / 4) ^ I.card
          ≤ (2 : ℝ) ^ (1 / 4 * (I.card : ℝ)) * (3 / 4) ^ I.card := by
            gcongr
            · norm_num
            · linarith
        _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4)) ^ I.card := by
            rw [mul_pow, ← rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← rpow_mul (by norm_num)]
        _ ≤ (exp (-(1 / 16))) ^ I.card := pow_le_pow_left₀ (by positivity) base_const _
        _ = exp (-((I.card : ℝ) / 16)) := by rw [← exp_nat_mul]; congr 1; ring
        _ ≤ exp (-((quarterRoot n : ℝ) / 12)) := exp_le_exp.2 (by linarith)
        _ ≤ (n : ℝ) * exp (-((quarterRoot n : ℝ) / 12)) := le_mul_of_one_le_left hexp0 hn1

end USOsuperpolynomial
