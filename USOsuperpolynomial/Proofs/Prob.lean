module

public import USOsuperpolynomial.Defs.Probability

/-! Elementary facts about `Prob`, `Expect` and `indep`. -/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal

variable {α β : Type*}

theorem prob_mono {μ : PMF α} {E F : α → Prop} (h : ∀ a, E a → F a) : Prob μ E ≤ Prob μ F :=
  μ.toOuterMeasure.mono fun a ha => h a ha

theorem prob_map (μ : PMF α) (f : α → β) (E : β → Prop) :
    Prob (μ.map f) E = Prob μ (fun a => E (f a)) := by
  unfold Prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem prob_false (μ : PMF α) : Prob μ (fun _ => False) = 0 := by
  simp [Prob]

theorem prob_eq_tsum (μ : PMF α) (E : α → Prop) [DecidablePred E] :
    Prob μ E = ∑' a, if E a then μ a else 0 := by
  unfold Prob
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  simp [Set.indicator_apply]

theorem prob_indep (μ : PMF α) (ν : PMF β) (E : α × β → Prop) :
    Prob (indep μ ν) E = ∑' b, ν b * Prob μ (fun a => E (a, b)) := by
  classical
  have h1 : Prob (indep μ ν) E = ∑' a, μ a * ∑' b, if E (a, b) then ν b else 0 := by
    unfold Prob indep
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun a => ?_
    congr 1
    have := prob_eq_tsum ν (fun b => E (a, b))
    unfold Prob at this
    rw [PMF.toOuterMeasure_map_apply]
    exact this
  rw [h1]
  simp_rw [prob_eq_tsum μ, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  split_ifs <;> simp [mul_comm]

theorem prob_indep_le (μ : PMF α) (ν : PMF β) (E : α × β → Prop) (c : ℝ≥0∞)
    (h : ∀ b, Prob μ (fun a => E (a, b)) ≤ c) : Prob (indep μ ν) E ≤ c := by
  rw [prob_indep]
  calc ∑' b, ν b * Prob μ (fun a => E (a, b)) ≤ ∑' b, ν b * c :=
        ENNReal.tsum_le_tsum fun b => by gcongr; exact h b
    _ = c := by rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

theorem expect_bind {γ : Type*} (μ : PMF α) (g : α → PMF γ) (f : γ → ℝ≥0∞) :
    Expect (μ.bind g) f = ∑' a, μ a * Expect (g a) f := by
  unfold Expect
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => tsum_congr fun x => ?_
  rw [mul_assoc]

theorem expect_pure (y : α) (f : α → ℝ≥0∞) : Expect (PMF.pure y) f = f y := by
  classical
  unfold Expect
  rw [tsum_eq_single y]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

theorem expect_map (μ : PMF α) (h : α → β) (f : β → ℝ≥0∞) :
    Expect (μ.map h) f = Expect μ (fun a => f (h a)) := by
  rw [← PMF.bind_pure_comp, expect_bind]
  simp [expect_pure, Expect]

theorem expect_indep (μ : PMF α) (ν : PMF β) (f : α × β → ℝ≥0∞) :
    Expect (indep μ ν) f = ∑' a, μ a * Expect ν (fun b => f (a, b)) := by
  unfold indep
  rw [expect_bind]
  simp_rw [expect_map]

theorem prob_eq_expect (μ : PMF α) (E : α → Prop) [DecidablePred E] :
    Prob μ E = Expect μ (fun a => if E a then 1 else 0) := by
  rw [prob_eq_tsum]
  unfold Expect
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [h]

theorem prob_indep' (μ : PMF α) (ν : PMF β) (E : α × β → Prop) :
    Prob (indep μ ν) E = ∑' a, μ a * Prob ν (fun b => E (a, b)) := by
  classical
  rw [prob_eq_expect, expect_indep]
  refine tsum_congr fun a => ?_
  rw [prob_eq_expect]

theorem prob_add_compl (μ : PMF α) (E : α → Prop) :
    Prob μ E + Prob μ (fun a => ¬E a) = 1 := by
  classical
  rw [prob_eq_tsum, prob_eq_tsum, ← ENNReal.tsum_add, ← μ.tsum_coe]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [h]

theorem prob_compl_ge (μ : PMF α) (E : α → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : Prob μ E ≤ ENNReal.ofReal δ) : ENNReal.ofReal (1 - δ) ≤ Prob μ (fun a => ¬E a) := by
  rw [ENNReal.ofReal_sub 1 hδ, ENNReal.ofReal_one, tsub_le_iff_left, ← prob_add_compl μ E]
  gcongr

theorem prob_or_le (μ : PMF α) (E F : α → Prop) :
    Prob μ (fun a => E a ∨ F a) ≤ Prob μ E + Prob μ F := by
  classical
  rw [prob_eq_tsum, prob_eq_tsum, prob_eq_tsum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

theorem markov (μ : PMF α) (f : α → ℝ≥0∞) (G : α → Prop) (c : ℝ≥0∞)
    (h : ∀ a, G a → c ≤ f a) : c * Prob μ G ≤ Expect μ f := by
  classical
  rw [prob_eq_tsum, ← ENNReal.tsum_mul_left]
  unfold Expect
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with hG
  · rw [mul_comm]; gcongr; exact h a hG
  · simp

theorem exists_of_lt_expect (μ : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞)
    (h : c < ∑' a, μ a * F a) : ∃ a ∈ μ.support, c < F a := by
  by_contra hcon
  push Not at hcon
  have : ∑' a, μ a * F a ≤ ∑' a, μ a * c := by
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ μ.support
    · gcongr; exact hcon a ha
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul] at this
  exact absurd h (not_lt.2 this)

/-- Averaging: if `f ≥ q` on an event of probability at least `1/2`, some `a`
in the support of `μ` has conditional expectation at least `c₀ ≤ q/3`. -/
theorem avg_bound (μ : PMF α) (ν : PMF β) (f : α × β → ℝ≥0∞) (G : α × β → Prop) (q : ℕ)
    (hq : 1 ≤ q) (hf : ∀ w, G w → (q : ℝ≥0∞) ≤ f w)
    (hG : ENNReal.ofReal (1 / 2) ≤ Prob (indep μ ν) G) (c₀ : ℝ) (hc : c₀ ≤ q / 3) :
    ∃ a ∈ μ.support, ENNReal.ofReal c₀ ≤ Expect ν (fun b => f (a, b)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ENNReal.ofReal (q / 2) ≤ Expect (indep μ ν) f := by
    refine le_trans ?_ (markov _ f G q hf)
    have : ENNReal.ofReal ((q : ℝ) / 2) = (q : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [this]
    gcongr
  have h2 : ENNReal.ofReal c₀ < ENNReal.ofReal (q / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  rw [expect_indep] at h1
  obtain ⟨a, ha, hlt⟩ := exists_of_lt_expect μ _ _ (lt_of_lt_of_le h2 h1)
  exact ⟨a, ha, hlt.le⟩

/-- The uniform distribution on a finite nonempty type. -/
noncomputable def unif (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

theorem prob_unif_le [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] (r : ℝ)
    (hr : 0 ≤ r) (h : ((Finset.univ.filter E).card : ℝ) ≤ r * Fintype.card α) :
    Prob (unif α) E ≤ ENNReal.ofReal r := by
  rw [prob_eq_tsum, tsum_fintype]
  simp only [unif, PMF.ofFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_natCast (Finset.card _), ← ENNReal.ofReal_natCast (Fintype.card α),
    ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal h

end USOsuperpolynomial
