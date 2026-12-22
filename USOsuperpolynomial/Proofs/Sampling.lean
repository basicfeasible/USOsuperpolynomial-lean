module

public import USOsuperpolynomial.Proofs.Prob
public import USOsuperpolynomial.Defs.Cube

/-! Random blocks for Lemma 6: the blocks drawn one after another on line 6 of
the pseudocode (`seqBlocks`), the fact that each of them is a uniformly random
`ℓ`-subset of the coordinate set (`seqBlocks_marginal`), and the Chernoff bound
for the number of certified outgoing coordinates of a block on which a fixed
vertex disagrees with a uniformly random target (`block_prob`). -/

@[expose] public section

namespace USOsuperpolynomial

open Finset
open scoped ENNReal

theorem choose_fraction_le {a n : ℕ} (ha : a ≤ n) (hn : 0 < n) (k : ℕ) :
    (a.choose k : ℝ) ≤ n.choose k * ((a : ℝ) / n) ^ k := by
  have bound : (a.descFactorial k : ℝ) ≤ n.descFactorial k * ((a : ℝ) / n) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
      have factor : ((a - k : ℕ) : ℝ) ≤ (n - k : ℕ) * ((a : ℝ) / n) := by
        by_cases h : k ≤ a
        · rw [Nat.cast_sub h, Nat.cast_sub (h.trans ha), ← mul_div_assoc,
            le_div_iff₀ (by exact_mod_cast hn)]
          have prod := mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ n by exact_mod_cast ha)
            (Nat.cast_nonneg (α := ℝ) k)
          linarith
        · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
          positivity
      calc
        _ ≤ ((n - k : ℕ) * ((a : ℝ) / n)) * (n.descFactorial k * ((a : ℝ) / n) ^ k) :=
          mul_le_mul factor ih (by positivity) (by positivity)
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_assoc] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast k.factorial_pos)

/-- Exponential moment of the intersection of a uniform `r`-subset of `S` with
`A ⊆ S` (sampling without replacement). -/
theorem subset_moment {α : Type*} [DecidableEq α] (S A : Finset α)
    (sub : A ⊆ S) (pos : 0 < S.card) (r : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ D ∈ S.powersetCard r, (1 + θ) ^ (D ∩ A).card ≤
      S.card.choose r * (1 + θ * (A.card : ℝ) / S.card) ^ r := by
  classical
  have moment (D : Finset α) (hD : D ∈ S.powersetCard r) :
      (1 + θ) ^ (D ∩ A).card = ∑ k ∈ range (r + 1),
        ∑ E ∈ A.powersetCard k, (if E ⊆ D then θ ^ k else 0) := by
    have eq (k : ℕ) : (A.powersetCard k).filter (fun E => E ⊆ D) = (D ∩ A).powersetCard k := by
      ext E
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    have le : (D ∩ A).card ≤ r :=
      (card_le_card inter_subset_left).trans (mem_powersetCard.mp hD).2.le
    have inner (k : ℕ) : ∑ E ∈ A.powersetCard k, (if E ⊆ D then θ ^ k else 0) =
        ((D ∩ A).card.choose k : ℝ) * θ ^ k := by
      rw [← sum_filter, eq, sum_const, card_powersetCard, nsmul_eq_mul]
    simp only [inner]
    have ext := sum_subset (f := fun k => ((D ∩ A).card.choose k : ℝ) * θ ^ k)
      (range_subset_range.2 (by omega : (D ∩ A).card + 1 ≤ r + 1))
      (fun k _ hk => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp)
    rw [← ext, add_comm 1 θ, add_pow]
    exact sum_congr rfl fun k _ => by rw [one_pow]; ring
  have count (k : ℕ) (hk : k ∈ range (r + 1)) :
      (∑ D ∈ S.powersetCard r, ∑ E ∈ A.powersetCard k, if E ⊆ D then θ ^ k else 0) =
        θ ^ k * (A.card.choose k * (((S.card - k).choose (r - k) : ℕ) : ℝ)) := by
    rw [Finset.sum_comm]
    have each (E : Finset α) (hE : E ∈ A.powersetCard k) :
        (∑ D ∈ S.powersetCard r, if E ⊆ D then θ ^ k else 0) =
          θ ^ k * (((S.card - k).choose (r - k) : ℕ) : ℝ) := by
      obtain ⟨small, size⟩ := mem_powersetCard.mp hE
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset _ _ _ (small.trans sub) (by
          rw [size]; simpa using hk), size, mul_comm]
    rw [sum_congr rfl each, sum_const, card_powersetCard, nsmul_eq_mul]
    ring
  rw [sum_congr rfl moment, sum_comm]
  calc
    _ = ∑ k ∈ range (r + 1), θ ^ k * (A.card.choose k * (((S.card - k).choose (r - k) : ℕ) : ℝ)) :=
      sum_congr rfl count
    _ ≤ ∑ k ∈ range (r + 1),
          S.card.choose r * ((θ * (A.card : ℝ) / S.card) ^ k * 1 ^ (r - k) * r.choose k) := by
      apply sum_le_sum
      intro k hk
      have eq : (S.card.choose r : ℝ) * r.choose k =
          S.card.choose k * (((S.card - k).choose (r - k) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := S.card) (k := r) (s := k) (by simpa using hk)
      have cf := choose_fraction_le (card_le_card sub) pos k
      have hθk : 0 ≤ θ ^ k := pow_nonneg hθ k
      have e2 : (θ * (A.card : ℝ) / S.card) ^ k = θ ^ k * ((A.card : ℝ) / S.card) ^ k := by
        rw [mul_div_assoc, mul_pow]
      calc θ ^ k * (A.card.choose k * (((S.card - k).choose (r - k) : ℕ) : ℝ))
          ≤ θ ^ k * (S.card.choose k * ((A.card : ℝ) / S.card) ^ k *
              (((S.card - k).choose (r - k) : ℕ) : ℝ)) := by gcongr
        _ = _ := by
          rw [e2, one_pow]
          linear_combination (-(θ ^ k * ((A.card : ℝ) / S.card) ^ k)) * eq
    _ = _ := by
      rw [add_comm 1, add_pow, mul_sum]

variable {ι : Type*} [DecidableEq ι]

instance (I : Finset ι) : Nonempty (Fin I.card ≃ ↥I) := ⟨I.equivFin.symm⟩

/-- Block `j` of the enumeration `e` of `I`, for block size `ℓ`: the coordinates
at positions `jℓ, …, (j+1)ℓ - 1`. -/
def blk (ℓ : ℕ) (I : Finset ι) (e : Fin I.card ≃ ↥I) (j : ℕ) : Finset ι :=
  ((univ.filter fun i : Fin I.card => j * ℓ ≤ i.1 ∧ i.1 < (j + 1) * ℓ).map e.toEmbedding).map
    (Function.Embedding.subtype _)

variable {ℓ : ℕ} {I : Finset ι} {e : Fin I.card ≃ ↥I} {j : ℕ}

theorem mem_blk {x : ι} : x ∈ blk ℓ I e j ↔
    ∃ i : Fin I.card, (j * ℓ ≤ i.1 ∧ i.1 < (j + 1) * ℓ) ∧ ((e i : ↥I) : ι) = x := by
  unfold blk
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_map.1 h
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hy
    exact ⟨i, (mem_filter.1 hi).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_map.2 ⟨e i, mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩, rfl⟩

theorem blk_subset : blk ℓ I e j ⊆ I := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_blk.1 hx
  exact (e i).2

theorem card_positions {d : ℕ} (hj : (j + 1) * ℓ ≤ d) :
    (univ.filter fun i : Fin d => j * ℓ ≤ i.1 ∧ i.1 < (j + 1) * ℓ).card = ℓ := by
  have h : (univ.filter fun i : Fin d => j * ℓ ≤ i.1 ∧ i.1 < (j + 1) * ℓ).map Fin.valEmbedding =
      Finset.Ico (j * ℓ) ((j + 1) * ℓ) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, h, rfl⟩; exact h
    · intro h; exact ⟨⟨x, by omega⟩, h, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico, add_one_mul]
  omega

theorem card_blk (hj : (j + 1) * ℓ ≤ I.card) : (blk ℓ I e j).card = ℓ := by
  unfold blk
  rw [card_map, card_map, card_positions hj]

theorem blk_disjoint {j' : ℕ} (h : j' < j) : Disjoint (blk ℓ I e j') (blk ℓ I e j) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨i1, hi1, e1⟩ := mem_blk.1 h1
  obtain ⟨i2, hi2, e2⟩ := mem_blk.1 h2
  have : i1 = i2 := e.injective (Subtype.ext (e1.trans e2.symm))
  subst this
  have : (j' + 1) * ℓ ≤ j * ℓ := Nat.mul_le_mul_right ℓ h
  omega

/-! ### Line 6 of the pseudocode: drawing the blocks one after another -/

theorem expect_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : Expect μ (fun _ => c) = c := by
  unfold Expect
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- A uniformly random `ℓ`-subset of `I` (the empty set if there is none). -/
noncomputable def unifSub (ℓ : ℕ) (I : Finset ι) : PMF (Finset ι) :=
  if h : ℓ ≤ I.card then
    PMF.ofFinset
      (fun A => if A ∈ I.powersetCard ℓ then ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ else 0)
      (I.powersetCard ℓ)
      (by
        have e : ∀ A ∈ I.powersetCard ℓ,
            (if A ∈ I.powersetCard ℓ then ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ else 0) =
              ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ := fun A hA => by simp only [hA, ite_true]
        rw [sum_congr rfl e, sum_const, card_powersetCard, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.choose_pos h).ne')
          (ENNReal.natCast_ne_top _))
      (fun A hA => by simp only [hA, ite_false])
  else PMF.pure ∅

theorem unifSub_support {ℓ : ℕ} {I : Finset ι} (h : ℓ ≤ I.card) :
    ∀ D ∈ (unifSub ℓ I).support, D ∈ I.powersetCard ℓ := by
  intro D hD
  rw [PMF.mem_support_iff] at hD
  simp only [unifSub, h, ↓reduceDIte, PMF.ofFinset_apply] at hD
  by_contra hn
  simp only [hn, ite_false, ne_eq, not_true_eq_false] at hD

theorem expect_unifSub {ℓ : ℕ} {I : Finset ι} (h : ℓ ≤ I.card) (f : Finset ι → ℝ≥0∞) :
    Expect (unifSub ℓ I) f =
      ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ A ∈ I.powersetCard ℓ, f A := by
  unfold Expect
  simp only [unifSub, h, ↓reduceDIte, PMF.ofFinset_apply]
  rw [tsum_eq_sum (s := I.powersetCard ℓ) (fun A hA => by
    simp only [hA, ite_false, zero_mul]), mul_sum]
  exact sum_congr rfl fun A hA => by simp only [hA, ite_true]

/-- The family `D, F 0, F 1, …`. -/
def consF (D : Finset ι) (F : ℕ → Finset ι) : ℕ → Finset ι
  | 0 => D
  | j + 1 => F j

/-- Lines 5–6 of the pseudocode: for `j = 0, …, g - 1`, the block `D_j` is drawn
uniformly among the `ℓ`-subsets of `I \ (D_0 ∪ ⋯ ∪ D_{j-1})`. -/
noncomputable def seqBlocks (ℓ : ℕ) : ℕ → Finset ι → PMF (ℕ → Finset ι)
  | 0, _ => PMF.pure fun _ => ∅
  | g + 1, I => (unifSub ℓ I).bind fun D => (seqBlocks ℓ g (I \ D)).map (consF D)

theorem expect_seqBlocks_succ (ℓ g : ℕ) (I : Finset ι) (f : (ℕ → Finset ι) → ℝ≥0∞) :
    Expect (seqBlocks ℓ (g + 1) I) f =
      Expect (unifSub ℓ I) (fun D =>
        Expect (seqBlocks ℓ g (I \ D)) (fun F => f (consF D F))) := by
  rw [seqBlocks, expect_bind]
  simp only [expect_map]
  rfl

/-- The blocks of line 6 are pairwise disjoint `ℓ`-subsets of `I`. -/
theorem seqBlocks_support (ℓ : ℕ) : ∀ (g : ℕ) (I : Finset ι), g * ℓ ≤ I.card →
    ∀ F ∈ (seqBlocks ℓ g I).support, ∀ j < g,
      F j ⊆ I ∧ (F j).card = ℓ ∧ ∀ j' < j, Disjoint (F j') (F j)
  | 0, _, _, _, _, j, hj => by omega
  | g + 1, I, hg, F, hF, j, hj => by
    have hℓ : ℓ ≤ I.card := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos g)).trans hg
    rw [seqBlocks] at hF
    obtain ⟨D, hD, hFm⟩ := (PMF.mem_support_bind_iff _ _ _).1 hF
    obtain ⟨F', hF', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hFm
    obtain ⟨hDI, hDc⟩ := mem_powersetCard.1 (unifSub_support hℓ D hD)
    have hc : (I \ D).card = I.card - ℓ := by rw [card_sdiff_of_subset hDI, hDc]
    have ih := seqBlocks_support ℓ g (I \ D)
      (by rw [hc]; have := add_one_mul g ℓ; omega) F' hF'
    cases j with
    | zero => exact ⟨hDI, hDc, fun j' hj' => by omega⟩
    | succ j =>
      obtain ⟨h1, h2, h3⟩ := ih j (by omega)
      refine ⟨h1.trans sdiff_subset, h2, fun j' hj' => ?_⟩
      cases j' with
      | zero => exact (disjoint_of_subset_left h1 sdiff_disjoint).symm
      | succ j' => exact h3 j' (by omega)

/-- Each block of line 6 is a uniformly random `ℓ`-subset of `I`. For the first
block this holds by definition. A later block is, given the first block `D`, a
uniformly random `ℓ`-subset of `I \ D` by induction, and every `ℓ`-subset `A`
of `I` is disjoint from the same number of `ℓ`-subsets `D`. -/
theorem seqBlocks_marginal (ℓ : ℕ) : ∀ (g : ℕ) (I : Finset ι) (j : ℕ), j < g →
    g * ℓ ≤ I.card → ∀ f : Finset ι → ℝ≥0∞,
      Expect (seqBlocks ℓ g I) (fun F => f (F j)) =
        ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ A ∈ I.powersetCard ℓ, f A
  | 0, _, j, hj, _, _ => by omega
  | g + 1, I, j, hj, hg, f => by
    have hℓ : ℓ ≤ I.card := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos g)).trans hg
    rw [expect_seqBlocks_succ]
    cases j with
    | zero =>
      simp only [consF, expect_const]
      exact expect_unifSub hℓ f
    | succ j =>
      simp only [consF]
      rw [expect_unifSub hℓ]
      have h2ℓ : 2 * ℓ ≤ I.card := (Nat.mul_le_mul_right ℓ (by omega : 2 ≤ g + 1)).trans hg
      have hin : ∀ D ∈ I.powersetCard ℓ,
          Expect (seqBlocks ℓ g (I \ D)) (fun F => f (F j)) =
            (((I.card - ℓ).choose ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ A ∈ (I \ D).powersetCard ℓ, f A := by
        intro D hD
        obtain ⟨hDI, hDc⟩ := mem_powersetCard.1 hD
        have hc : (I \ D).card = I.card - ℓ := by rw [card_sdiff_of_subset hDI, hDc]
        have := seqBlocks_marginal ℓ g (I \ D) j (by omega)
          (by rw [hc]; have := add_one_mul g ℓ; omega) f
        rw [hc] at this
        exact this
      have hswap : ∑ D ∈ I.powersetCard ℓ, ∑ A ∈ (I \ D).powersetCard ℓ, f A =
          ∑ A ∈ I.powersetCard ℓ, ∑ D ∈ (I \ A).powersetCard ℓ, f A := by
        refine sum_comm' fun D A => ?_
        simp only [mem_powersetCard, subset_sdiff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
          exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3, h5⟩
        · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3, h5⟩
          exact ⟨⟨h1, h2⟩, ⟨h3, h4.symm⟩, h5⟩
      have hcnt : ∀ A ∈ I.powersetCard ℓ, ∑ D ∈ (I \ A).powersetCard ℓ, f A =
          (((I.card - ℓ).choose ℓ : ℕ) : ℝ≥0∞) * f A := by
        intro A hA
        obtain ⟨hAI, hAc⟩ := mem_powersetCard.1 hA
        rw [sum_const, card_powersetCard, card_sdiff_of_subset hAI, hAc, nsmul_eq_mul]
      have hC0 : (((I.card - ℓ).choose ℓ : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
      rw [sum_congr rfl hin, ← mul_sum, hswap, sum_congr rfl hcnt, ← mul_sum, ← mul_assoc _ _ (∑ A ∈ I.powersetCard ℓ, f A),
        ENNReal.inv_mul_cancel hC0 (ENNReal.natCast_ne_top _), one_mul]

variable [Fintype ι]

/-- Number of coordinates of `D` in `W` on which `x` disagrees with `v`. -/
def hits (D W : Finset ι) (x v : Vertex ι) : ℕ := (D.filter fun i => i ∈ W ∧ x i ≠ v i).card

theorem sum_vertex_pow (D W : Finset ι) (x : Vertex ι) :
    ∑ v : Vertex ι, (2 / 3 : ℝ) ^ hits D W x v =
      (5 / 6) ^ (D ∩ W).card * 2 ^ Fintype.card ι := by
  classical
  let f : ι → Bool → ℝ := fun i b => if i ∈ D ∧ i ∈ W ∧ x i ≠ b then 2 / 3 else 1
  have hpow : ∀ v : Vertex ι, (2 / 3 : ℝ) ^ hits D W x v = ∏ i, f i (v i) := by
    intro v
    have hX : (D.filter fun i => i ∈ W ∧ x i ≠ v i) =
        univ.filter (fun i => i ∈ D ∧ i ∈ W ∧ x i ≠ v i) := by ext i; simp
    unfold hits
    rw [hX, ← Finset.prod_const, Finset.prod_filter]
  have hsum : ∀ i, ∑ b, f i b = 2 * (if i ∈ D ∩ W then (5 / 6 : ℝ) else 1) := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ D ∧ i ∈ W
    · have hi' : i ∈ D ∩ W := mem_inter.2 hi
      cases hx : x i <;> simp [f, hi.1, hi.2, hi', hx] <;> norm_num
    · have hi' : i ∉ D ∩ W := fun h => hi (mem_inter.1 h)
      have hf : ∀ b, f i b = 1 := fun b => by
        simp only [f]; rw [if_neg]; exact fun h => hi ⟨h.1, h.2.1⟩
      rw [hf, hf]; simp only [hi', if_false]; norm_num
  simp_rw [hpow]
  rw [← Fintype.prod_sum]
  simp_rw [hsum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.card_univ]
  ring

/-- For every block `D`, at most a `(3/2)^m (5/6)^{|D ∩ W|}` fraction of the
targets `v` leaves fewer than `m` coordinates of `D ∩ W` on which `x` disagrees
with `v` (Markov's inequality for `(2/3)^X`). -/
theorem vertex_count (D W : Finset ι) (x : Vertex ι) (m : ℕ) :
    ((univ.filter fun v : Vertex ι => hits D W x v < m).card : ℝ) ≤
      ((3 / 2 : ℝ) ^ m * (5 / 6) ^ (D ∩ W).card) * Fintype.card (Vertex ι) := by
  classical
  have hV : (Fintype.card (Vertex ι) : ℝ) = 2 ^ Fintype.card ι := by simp [Vertex]
  calc ((univ.filter fun v : Vertex ι => hits D W x v < m).card : ℝ)
      = ∑ v : Vertex ι, (if hits D W x v < m then (1 : ℝ) else 0) := by
        rw [card_filter]; push_cast; rfl
    _ ≤ ∑ v : Vertex ι, (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ hits D W x v := by
        refine sum_le_sum fun v _ => ?_
        split_ifs with h
        · have h1 : (2 / 3 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ hits D W x v :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
          have h2 : (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          nlinarith [pow_pos (show (0 : ℝ) < 3 / 2 by norm_num) m]
        · positivity
    _ = _ := by rw [← mul_sum, sum_vertex_pow, hV]; ring

/-- The moment of `|A ∩ W|` for a uniformly random `ℓ`-subset `A` of `I`. -/
theorem subset_exp (I W : Finset ι) (hW : W ⊆ I) (ℓ m : ℕ) (hI : 0 < I.card)
    (hℓ : ℓ ≤ I.card) (hμ : 3 * (m : ℝ) * I.card ≤ ℓ * W.card) :
    ∑ A ∈ I.powersetCard ℓ, (5 / 6 : ℝ) ^ (A ∩ W).card ≤
      I.card.choose ℓ * Real.exp (-((m : ℝ) / 2)) := by
  classical
  have hC : (0 : ℝ) < (I.card.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓ
  have hmom := subset_moment I (I \ W) sdiff_subset hI ℓ (1 / 5) (by norm_num)
  have hterm : ∀ A ∈ I.powersetCard ℓ, (5 / 6 : ℝ) ^ (A ∩ W).card =
      (5 / 6) ^ ℓ * (1 + 1 / 5) ^ (A ∩ (I \ W)).card := by
    intro A hA
    obtain ⟨hAI, hAc⟩ := mem_powersetCard.1 hA
    have hsplit : (A ∩ W).card + (A ∩ (I \ W)).card = ℓ := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_sdiff_of_subset hW,
        inter_eq_left.2 hAI, hAc]
      exact disjoint_left.2 fun i h1 h2 =>
        (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2
    have h56 : (5 / 6 : ℝ) ^ ℓ = (5 / 6) ^ (A ∩ W).card * (5 / 6) ^ (A ∩ (I \ W)).card := by
      rw [← pow_add, hsplit]
    rw [h56, mul_assoc, ← mul_pow]
    norm_num
  rw [sum_congr rfl hterm, ← mul_sum]
  have hdpos : (0 : ℝ) < I.card := by exact_mod_cast hI
  have hWd : (W.card : ℝ) ≤ I.card := by exact_mod_cast card_le_card hW
  have hsd : ((I \ W).card : ℝ) = I.card - W.card := by
    rw [card_sdiff_of_subset hW, Nat.cast_sub (card_le_card hW)]
  calc (5 / 6 : ℝ) ^ ℓ * ∑ A ∈ I.powersetCard ℓ, (1 + 1 / 5 : ℝ) ^ (A ∩ (I \ W)).card
      ≤ (5 / 6) ^ ℓ * (I.card.choose ℓ * (1 + 1 / 5 * ((I \ W).card : ℝ) / I.card) ^ ℓ) := by
        gcongr
    _ = I.card.choose ℓ * (1 - (W.card : ℝ) / (6 * I.card)) ^ ℓ := by
        rw [hsd, mul_left_comm, ← mul_pow]
        congr 2
        field_simp
        ring
    _ ≤ I.card.choose ℓ * (Real.exp (-((W.card : ℝ) / (6 * I.card)))) ^ ℓ := by
        gcongr
        · rw [sub_nonneg, div_le_one (by positivity)]; linarith
        · have := Real.add_one_le_exp (-((W.card : ℝ) / (6 * I.card))); linarith
    _ = I.card.choose ℓ * Real.exp (-(ℓ * (W.card : ℝ) / (6 * I.card))) := by
        rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ I.card.choose ℓ * Real.exp (-((m : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC.le
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith

/-- Chernoff bound for one block (proof of Lemma 13, concentration bound): if `W ⊆ I` has
`ℓ|W| ≥ 3m|I|`, then with probability at least `1 - e^{-m/12}` block `j` of
line 6 contains at least `m` coordinates of `W` on which `x` disagrees with a
uniformly random target. -/
theorem block_prob (I : Finset ι) (ℓ g j : ℕ) (hj : j < g) (hg : g * ℓ ≤ I.card)
    (W : Finset ι) (hW : W ⊆ I) (x : Vertex ι) (m : ℕ) (hI : 0 < I.card)
    (hμ : 3 * (m : ℝ) * I.card ≤ ℓ * W.card) :
    Prob (indep (seqBlocks ℓ g I) (unif (Vertex ι)))
        (fun ev => hits (ev.1 j) W x ev.2 < m) ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / 12))) := by
  classical
  have hℓ : ℓ ≤ I.card := (Nat.le_mul_of_pos_left ℓ (by omega : 0 < g)).trans hg
  have hC : (0 : ℝ) < (I.card.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓ
  have h32 : (3 / 2 : ℝ) ≤ Real.exp (5 / 12) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 12 by norm_num)
    norm_num at this
    linarith
  have hexp : Real.exp (-((m : ℝ) / 12)) =
      Real.exp ((m : ℝ) * (5 / 12)) * Real.exp (-((m : ℝ) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [prob_indep']
  calc ∑' F, seqBlocks ℓ g I F * Prob (unif (Vertex ι)) (fun v => hits (F j) W x v < m)
      ≤ ∑' F, seqBlocks ℓ g I F *
          ENNReal.ofReal ((3 / 2 : ℝ) ^ m * (5 / 6) ^ (F j ∩ W).card) :=
        ENNReal.tsum_le_tsum fun F => mul_le_mul' le_rfl
          (prob_unif_le _ _ (by positivity) (vertex_count (F j) W x m))
    _ = Expect (seqBlocks ℓ g I) (fun F =>
          (fun A => ENNReal.ofReal ((3 / 2 : ℝ) ^ m * (5 / 6) ^ (A ∩ W).card)) (F j)) := rfl
    _ = ((I.card.choose ℓ : ℕ) : ℝ≥0∞)⁻¹ * ∑ A ∈ I.powersetCard ℓ,
          ENNReal.ofReal ((3 / 2 : ℝ) ^ m * (5 / 6) ^ (A ∩ W).card) :=
        seqBlocks_marginal ℓ g I j hj hg
          (fun A => ENNReal.ofReal ((3 / 2 : ℝ) ^ m * (5 / 6) ^ (A ∩ W).card))
    _ = ENNReal.ofReal ((∑ A ∈ I.powersetCard ℓ, (3 / 2 : ℝ) ^ m * (5 / 6) ^ (A ∩ W).card) /
          I.card.choose ℓ) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => by positivity),
          ENNReal.ofReal_div_of_pos hC, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 12))) := ENNReal.ofReal_le_ofReal (by
        rw [← mul_sum, div_le_iff₀ hC]
        calc (3 / 2 : ℝ) ^ m * ∑ A ∈ I.powersetCard ℓ, (5 / 6 : ℝ) ^ (A ∩ W).card
            ≤ (Real.exp (5 / 12)) ^ m * (I.card.choose ℓ * Real.exp (-((m : ℝ) / 2))) := by
              gcongr
              exact subset_exp I W hW ℓ m hI hℓ hμ
          _ = _ := by rw [← Real.exp_nat_mul, hexp]; ring)

end USOsuperpolynomial
