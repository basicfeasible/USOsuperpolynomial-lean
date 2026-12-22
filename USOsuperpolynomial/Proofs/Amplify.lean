module

public import USOsuperpolynomial.Proofs.Sampling
public import USOsuperpolynomial.Proofs.Player
public import USOsuperpolynomial.Proofs.Route
public import USOsuperpolynomial.Proofs.Estimates
public import USOsuperpolynomial.Defs.Hardness

/-! Proposition 7 (`lem:amplify`) and Lemma 13 (`lem:amp-reaching-depth`).

The hard distribution is the distribution `samp` of the certified USO assigned
to the root: the certified USO of the outcome tree drawn by `sampT`
(Definition 8 and Algorithm 1). Proposition 7 (`amplify_samp`) is obtained as in
the paper from Lemma 12 (`Tree.route_short`) and Lemma 13 (`deep_query`).

The proof of Lemma 13 is organized differently from the paper's. The paper
calls a node consistent if the first `q` queries visiting it have routes ending
at it, shows that a node is inconsistent with probability at most `2p`, and
takes a union bound over the first `1 + mn` distinct nodes visited. Here the
same bound `2p(1 + mn)` is proved by induction on the remaining depth
`r = m - h` of a node: for players that may stop and make at most `r q`
queries, the probability of querying a vertex whose route below the node has
length `r` is at most the expected value of the potential `W`,

  `ε · (number of visited nodes, at most 1 + n ⌊t/q⌋)`,

where `t` is the number of queries the player makes in the subtree and
`ε = p + q n e^{-m/12} ≤ 2p` bounds the probability of the failure event at one
node (`root_fail`: hardness of the distribution of line 4 plus the
concentration bound for the blocks). Outside the failure event the first `q`
queries at the node are answered as by the sample `A` of line 4 and their
routes end at the node (`node_good`, `node_sum`); this is the paper's
consistency of the node. -/

@[expose] public section

namespace USOsuperpolynomial

open scoped ENNReal
open Finset CertPair

section ProbExtra

variable {α β : Type*}

theorem expect_mono_supp {μ : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, f a ≤ g a) :
    Expect μ f ≤ Expect μ g := by
  unfold Expect
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).2 ha))

theorem expect_mono {μ : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    Expect μ f ≤ Expect μ g := expect_mono_supp fun a _ => h a

theorem expect_congr_supp {μ : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, f a = g a) :
    Expect μ f = Expect μ g :=
  le_antisymm (expect_mono_supp fun a ha => (h a ha).le) (expect_mono_supp fun a ha => (h a ha).ge)

theorem expect_add (μ : PMF α) (f g : α → ℝ≥0∞) :
    Expect μ (fun a => f a + g a) = Expect μ f + Expect μ g := by
  unfold Expect
  simp_rw [mul_add]
  exact ENNReal.tsum_add

theorem expect_sum {κ : Type*} (μ : PMF α) (s : Finset κ) (f : κ → α → ℝ≥0∞) :
    Expect μ (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, Expect μ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Expect]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [expect_add, ih]

theorem expect_comm (μ : PMF α) (ν : PMF β) (h : α → β → ℝ≥0∞) :
    Expect μ (fun a => Expect ν (fun b => h a b)) =
      Expect ν (fun b => Expect μ (fun a => h a b)) := by
  unfold Expect
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  ring

theorem expect_bind' {γ : Type*} (μ : PMF α) (g : α → PMF γ) (f : γ → ℝ≥0∞) :
    Expect (μ.bind g) f = Expect μ (fun a => Expect (g a) f) := by
  rw [expect_bind]; rfl

theorem prob_congr_supp {μ : PMF α} {E F : α → Prop} (h : ∀ a ∈ μ.support, E a ↔ F a) :
    Prob μ E = Prob μ F := by
  classical
  rw [prob_eq_expect, prob_eq_expect]
  exact expect_congr_supp fun a ha => by simp only [h a ha]

theorem prob_le_one (μ : PMF α) (E : α → Prop) : Prob μ E ≤ 1 := by
  rw [← prob_add_compl μ E]; exact le_self_add

theorem prob_exists_lt (μ : PMF α) (E : ℕ → α → Prop) (c : ℝ≥0∞) :
    ∀ N : ℕ, (∀ k < N, Prob μ (E k) ≤ c) → Prob μ (fun a => ∃ k < N, E k a) ≤ N * c
  | 0, _ => by
    refine (prob_mono (F := fun _ => False) ?_).trans (by rw [prob_false]; exact zero_le)
    rintro a ⟨k, hk, -⟩
    omega
  | N + 1, h => by
    have ih := prob_exists_lt μ E c N (fun k hk => h k (by omega))
    refine (prob_mono (F := fun a => (∃ k < N, E k a) ∨ E N a) ?_).trans
      ((prob_or_le _ _ _).trans ?_)
    · rintro a ⟨k, hk, hE⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
      · exact Or.inl ⟨k, h', hE⟩
      · exact Or.inr hE
    · push_cast
      rw [add_mul, one_mul]
      exact add_le_add ih (h N (by omega))

/-- Independent samples `C 0, …, C (g-1)` with `C j ∼ κ j`; the other values are `d`. -/
noncomputable def prodPMF (κ : ℕ → PMF β) (d : β) : ℕ → PMF (ℕ → β)
  | 0 => PMF.pure (fun _ => d)
  | g + 1 => (prodPMF κ d g).bind fun C => (κ g).map fun c => Function.update C g c

theorem expect_prod_succ (κ : ℕ → PMF β) (d : β) (g : ℕ) (f : (ℕ → β) → ℝ≥0∞) :
    Expect (prodPMF κ d (g + 1)) f =
      Expect (prodPMF κ d g) (fun C => Expect (κ g) (fun c => f (Function.update C g c))) := by
  rw [prodPMF, expect_bind']
  simp only [expect_map]

/-- Resampling one coordinate of a product distribution does not change it. -/
theorem expect_prod_coord (κ : ℕ → PMF β) (d : β) :
    ∀ (g j : ℕ), j < g → ∀ f : (ℕ → β) → ℝ≥0∞,
      Expect (prodPMF κ d g) f =
        Expect (prodPMF κ d g) (fun C => Expect (κ j) (fun c => f (Function.update C j c)))
  | 0, j, hj, _ => by omega
  | g + 1, j, hj, f => by
    rw [expect_prod_succ, expect_prod_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · rw [expect_prod_coord κ d g j hlt]
      refine expect_mono (fun C => le_of_eq ?_) |>.antisymm (expect_mono fun C => le_of_eq ?_)
      · rw [expect_comm]
        refine expect_congr_supp fun c _ => expect_congr_supp fun c' _ => ?_
        rw [Function.update_comm (Nat.ne_of_lt hlt)]
      · rw [expect_comm]
        refine expect_congr_supp fun c _ => expect_congr_supp fun c' _ => ?_
        rw [Function.update_comm (Nat.ne_of_lt hlt)]
    · refine expect_congr_supp fun C _ => ?_
      simp only [Function.update_idem]
      rw [expect_const]

theorem prob_mono_supp {μ : PMF α} {E F : α → Prop} (h : ∀ a ∈ μ.support, E a → F a) :
    Prob μ E ≤ Prob μ F := by
  classical
  rw [prob_eq_expect, prob_eq_expect]
  refine expect_mono_supp fun a ha => ?_
  by_cases h1 : E a
  · simp only [h1, h a ha h1, ite_true, le_refl]
  · simp only [h1, ite_false]; exact zero_le

theorem prod_support (κ : ℕ → PMF β) (d : β) : ∀ (g : ℕ) (C : ℕ → β),
    C ∈ (prodPMF κ d g).support → ∀ j < g, C j ∈ (κ j).support
  | 0, _, _, j, hj => by omega
  | g + 1, C, hC, j, hj => by
    rw [prodPMF] at hC
    obtain ⟨C', hC', h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hC
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
      exact prod_support κ d g C' hC' j hlt
    · rw [Function.update_self]; exact hc

theorem indep_support_fst {μ : PMF α} {ν : PMF β} {w : α × β}
    (h : w ∈ (indep μ ν).support) : w.1 ∈ μ.support := by
  unfold indep at h
  obtain ⟨a, ha, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ha

end ProbExtra

/-! ### The potential -/

/-- Bound on the number of nodes visited with `t` queries, each visit of a
further node costing `q` queries. -/
def w1 (n q t : ℕ) : ℕ := if t = 0 then 0 else 1 + n * (t / q)

/-- The potential. -/
noncomputable def W (ε : ℝ≥0∞) (n q t : ℕ) : ℝ≥0∞ := ε * (w1 n q t : ℝ≥0∞)

theorem W_sum (ε : ℝ≥0∞) (t : ℕ → ℕ) (g n q T : ℕ) (hq : 1 ≤ q) (hg : g ≤ n) (hT : T ≠ 0)
    (hs : ∑ j ∈ range g, t j ≤ T - q) :
    ε + ∑ j ∈ range g, W ε n q (t j) ≤ W ε n q T := by
  obtain ⟨h1, -⟩ := potential_le t g n q 0 T hq hg hs
  unfold W
  rw [← mul_sum, ← Nat.cast_sum]
  have e : (w1 n q T : ℝ≥0∞) = 1 + ((n * (T / q) : ℕ) : ℝ≥0∞) := by
    simp only [w1, hT, ite_false]; push_cast; rfl
  rw [e, mul_add, mul_one]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (Nat.cast_le.2 h1))

theorem W_ge_eps (ε : ℝ≥0∞) (n q T : ℕ) (hT : T ≠ 0) : ε ≤ W ε n q T := by
  unfold W
  have h1 : 1 ≤ w1 n q T := by simp only [w1, hT, ite_false]; omega
  calc ε = ε * 1 := (mul_one _).symm
    _ ≤ ε * (w1 n q T : ℝ≥0∞) := mul_le_mul' le_rfl (by exact_mod_cast h1)

/-! ### One node -/

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A fixed pair used for unused positions. -/
def dummy : CertPair ι := CertPair.uniform ∅ fun _ => false

open Classical in
/-- Replace a pair outside `R(I)` by a fixed member of `R(I)`. Pairs drawn from
the distributions below are in `R(I)`, so this changes nothing on their support;
it makes the node construction total. -/
noncomputable def fix (I : Finset ι) (P : CertPair ι) : CertPair ι :=
  if CFR I P then P else CertPair.uniform I (fun _ => false)

theorem fix_cfr (I : Finset ι) (P : CertPair ι) : CFR I (fix I P) := by
  unfold fix
  split_ifs with h
  · exact h
  · exact CFR.uniform I _

theorem fix_eq {I : Finset ι} {P : CertPair ι} (h : CFR I P) : fix I P = P := by
  simp [fix, h]

open Classical in
/-- The faces of line 6: all `K` of size `fs` inside one of the blocks. -/
noncomputable def faceList (fs g : ℕ) (I : Finset ι) (D : ℕ → Finset ι) : List (Finset ι) :=
  (I.powerset.filter fun K => ∃ j < g, K ∈ (D j).powersetCard fs).toList

theorem mem_faceList {fs g : ℕ} {I : Finset ι} {D : ℕ → Finset ι} {K : Finset ι} :
    K ∈ faceList fs g I D ↔ K ⊆ I ∧ ∃ j < g, K ∈ (D j).powersetCard fs := by
  simp [faceList]

open Classical in
/-- The reorientation of line 7, chosen by Lemma 5. -/
noncomputable def place (I : Finset ι) (v : Vertex ι) (Ds : List (Finset ι)) (P : CertPair ι) :
    CertPair ι :=
  if h : CFR I P ∧ ∀ D ∈ Ds, D ⊆ I then Classical.choose (place_faces_strong v Ds h.1 h.2) else P

theorem place_spec {I : Finset ι} {v : Vertex ι} {Ds : List (Finset ι)} {P : CertPair ι}
    (hP : CFR I P) (hDs : ∀ D ∈ Ds, D ⊆ I) :
    CFR I (place I v Ds P) ∧
    (∀ D ∈ Ds, (place I v Ds P).CertifiedFace D v ∧
      ∀ x, ¬InFace D v x → (place I v Ds P).HasEscape D v x) ∧
    (∀ x, (∀ D ∈ Ds, P.HasEscape D v x) → (place I v Ds P).out x = P.out x) := by
  unfold place
  rw [dif_pos ⟨hP, hDs⟩]
  have := Classical.choose_spec (place_faces_strong v Ds hP hDs)
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem blk_idx {ℓ d j : ℕ} (hj : j < d / ℓ) : (j + 1) * ℓ ≤ d :=
  (Nat.mul_le_mul_right ℓ hj).trans (Nat.div_mul_le_self d ℓ)

open Classical in
/-- The blocks used by a node, given the family `D` drawn on line 6: `D` itself
if it consists of `g = ⌊|I|/ℓ⌋` pairwise disjoint `ℓ`-subsets of `I`, and a fixed
such family otherwise. Families drawn on line 6 have this property
(`seqBlocks_support`), so this changes nothing on their support; it makes the
node construction total. -/
noncomputable def bl (p : Params) (I : Finset ι) (D : ℕ → Finset ι) : ℕ → Finset ι :=
  if (∀ j < I.card / p.blockSize,
      D j ⊆ I ∧ (D j).card = p.blockSize ∧ ∀ j' < j, Disjoint (D j') (D j))
  then D else blk p.blockSize I (Classical.arbitrary _)

theorem bl_spec (p : Params) (I : Finset ι) (D : ℕ → Finset ι) : ∀ j < I.card / p.blockSize,
    bl p I D j ⊆ I ∧ (bl p I D j).card = p.blockSize ∧
      ∀ j' < j, Disjoint (bl p I D j') (bl p I D j) := by
  unfold bl
  split_ifs with h
  · exact h
  · exact fun j hj => ⟨blk_subset, card_blk (blk_idx hj), fun j' hj' => blk_disjoint hj'⟩

theorem bl_eq {p : Params} {I : Finset ι} {D : ℕ → Finset ι}
    (h : ∀ j < I.card / p.blockSize,
      D j ⊆ I ∧ (D j).card = p.blockSize ∧ ∀ j' < j, Disjoint (D j') (D j)) : bl p I D = D := by
  unfold bl
  split_ifs
  rfl

theorem bl_subset (p : Params) (I : Finset ι) (D : ℕ → Finset ι) (j : ℕ)
    (hj : j < I.card / p.blockSize) : bl p I D j ⊆ I := (bl_spec p I D j hj).1

theorem bl_cards (p : Params) (I : Finset ι) (D : ℕ → Finset ι) :
    ∀ j < I.card / p.blockSize, (bl p I D j).card = p.blockSize := fun j hj => (bl_spec p I D j hj).2.1

theorem bl_disj (p : Params) (I : Finset ι) (D : ℕ → Finset ι) :
    ∀ j < I.card / p.blockSize, ∀ j' < j, Disjoint (bl p I D j') (bl p I D j) :=
  fun j hj => (bl_spec p I D j hj).2.2

/-- The random choices of a node other than the decoy and the children: the
blocks of line 6 and the target of line 1. -/
noncomputable def rnd (p : Params) (I : Finset ι) : PMF ((ℕ → Finset ι) × Vertex ι) :=
  indep (seqBlocks p.blockSize (I.card / p.blockSize) I) (unif (Vertex ι))

/-- The reoriented decoy of a node. -/
noncomputable def decoy (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) : CertPair ι :=
  place I v (faceList (p.blockSize - p.m + 1) (I.card / p.blockSize) I (bl p I e)) (fix I Y)

/-- The pair of child `j`. -/
noncomputable def kid (I : Finset ι) (D : ℕ → Finset ι) (C : ℕ → CertPair ι) (j : ℕ) :
    CertPair ι := fix (I \ blocksUpTo D j) (C j)

/-- The pair returned by a node (lines 4–14 of the pseudocode) with decoy `Y`,
blocks `e` drawn on line 6, target `v` and child pairs `C`. -/
noncomputable def nodeOf (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (C : ℕ → CertPair ι) : CertPair ι :=
  nodePair (p.blockSize - p.m + 1) v (decoy p I Y e v) (I.card / p.blockSize) (bl p I e)
    (kid I (bl p I e) C)

theorem node_hyp (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (C : ℕ → CertPair ι) :
    NodeHyp I v (decoy p I Y e v) (I.card / p.blockSize) (bl p I e) (kid I (bl p I e) C)
      (p.blockSize - p.m + 1) := by
  have hDs : ∀ K ∈ faceList (p.blockSize - p.m + 1) (I.card / p.blockSize) I (bl p I e), K ⊆ I :=
    fun K hK => (mem_faceList.1 hK).1
  have hs := place_spec (v := v) (fix_cfr I Y) hDs
  refine ⟨fun j hj => bl_subset p I e j hj, hs.1, fun j hj K hK =>
    hs.2.1 K (mem_faceList.2 ⟨?_, j, hj, hK⟩), fun j _ => fix_cfr _ _⟩
  exact (mem_powersetCard.1 hK).1.trans (bl_subset p I e j hj)

/-- The first block to which `x` is close, if any. -/
def routeOf (m : ℕ) (v : Vertex ι) (g : ℕ) (D : ℕ → Finset ι) (x : Vertex ι) : Option ℕ :=
  (List.range g).find? (fun j => decide (IsClose m v (D j) x))

/-- The answer at a vertex inside a placed face: toward `v` on `U`, the child's
answer elsewhere. -/
def mix (U : Finset ι) (v x : Vertex ι) (b : Answer ι) : Answer ι :=
  fun i => if i ∈ U then x i != v i else b i

/-- The certified outgoing coordinates at `x`. -/
def certOut (P : CertPair ι) (x : Vertex ι) : Finset ι :=
  univ.filter fun i => P.out x i = true ∧ P.cert x i = true

theorem node_far (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) (C : ℕ → CertPair ι) {x : Vertex ι}
    (hr : routeOf p.m v (I.card / p.blockSize) (bl p I e) x = none) :
    (nodeOf p I Y e v C).out x = (decoy p I Y e v).out x ∧
      I.card / p.blockSize * p.m ≤ (nodeOf p I Y e v C).certCount x := by
  unfold nodeOf
  have hnc : ∀ j < I.card / p.blockSize, ¬IsClose p.m v (bl p I e j) x := fun j hj => by
    have := find_range_none hr j hj
    simpa using this
  obtain ⟨ho, hesc⟩ := nodePair_far (node_hyp p I Y e v C) (bl_cards p I e) hm hml hnc
  exact ⟨ho, count_far (bl_disj p I e) (bl_cards p I e) hm hml hesc⟩

theorem node_close (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) (C : ℕ → CertPair ι) {x : Vertex ι}
    {j : ℕ} (hr : routeOf p.m v (I.card / p.blockSize) (bl p I e) x = some j) :
    j < I.card / p.blockSize ∧
    (nodeOf p I Y e v C).out x =
      mix (blocksUpTo (bl p I e) j) v x ((kid I (bl p I e) C j).out x) ∧
    j * p.m + (kid I (bl p I e) C j).certCount x ≤ (nodeOf p I Y e v C).certCount x := by
  unfold nodeOf
  obtain ⟨hj, hc, hfirst⟩ := find_range_some hr
  have hc' : IsClose p.m v (bl p I e j) x := by simpa using hc
  have hf' : ∀ j' < j, ¬IsClose p.m v (bl p I e j') x := fun j' h => by
    simpa using hfirst j' h
  have H := node_hyp p I Y e v C
  have hform := nodePair_close H (bl_cards p I e) hm hml hj hc' hf'
  refine ⟨hj, ?_, count_close (bl_disj p I e) hj (H.hC j hj) hform hf'⟩
  funext i
  unfold mix
  by_cases hi : i ∈ blocksUpTo (bl p I e) j
  · simp only [hi, ite_true]; exact ((hform i).1 hi).1
  · simp only [hi, ite_false]; exact ((hform i).2 hi).1

theorem node_out_congr (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) {C C' : ℕ → CertPair ι} {j : ℕ}
    (hC : ∀ j', j' ≠ j → C j' = C' j') {x : Vertex ι}
    (hr : routeOf p.m v (I.card / p.blockSize) (bl p I e) x ≠ some j) :
    (nodeOf p I Y e v C).out x = (nodeOf p I Y e v C').out x := by
  cases hr' : routeOf p.m v (I.card / p.blockSize) (bl p I e) x with
  | none => rw [(node_far p I Y e v hm hml C hr').1, (node_far p I Y e v hm hml C' hr').1]
  | some j' =>
    have hne : j' ≠ j := fun h => hr (h ▸ hr')
    rw [(node_close p I Y e v hm hml C hr').2.1, (node_close p I Y e v hm hml C' hr').2.1]
    unfold kid
    rw [hC j' hne]

/-- A vertex at which the decoy has, in every block, at least `m` certified
outgoing coordinates disagreeing with `v`: it is close to no block, and the node
answers like the decoy before reorientation. -/
theorem node_good (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) (C : ℕ → CertPair ι) {x : Vertex ι}
    (hx : ∀ j < I.card / p.blockSize, p.m ≤ hits (bl p I e j) (certOut (fix I Y) x) x v) :
    routeOf p.m v (I.card / p.blockSize) (bl p I e) x = none ∧
      (nodeOf p I Y e v C).out x = (fix I Y).out x := by
  have hr : routeOf p.m v (I.card / p.blockSize) (bl p I e) x = none := by
    unfold routeOf
    rw [List.find?_eq_none]
    intro j hj
    have h1 := hx j (List.mem_range.1 hj)
    have h2 : hits (bl p I e j) (certOut (fix I Y) x) x v ≤
        ((bl p I e j).filter fun i => x i ≠ v i).card :=
      card_le_card fun i hi => by
        rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
    intro hd
    have hd' := of_decide_eq_true hd
    unfold IsClose at hd'
    omega
  refine ⟨hr, ?_⟩
  rw [(node_far p I Y e v hm hml C hr).1]
  have hDs : ∀ K ∈ faceList (p.blockSize - p.m + 1) (I.card / p.blockSize) I (bl p I e), K ⊆ I :=
    fun K hK => (mem_faceList.1 hK).1
  refine (place_spec (v := v) (fix_cfr I Y) hDs).2.2 x fun K hK => ?_
  obtain ⟨-, j, hj, hKj⟩ := mem_faceList.1 hK
  obtain ⟨hKD, hKc⟩ := mem_powersetCard.1 hKj
  by_contra hne
  have hdis : Disjoint K
      ((bl p I e j).filter fun i => i ∈ certOut (fix I Y) x ∧ x i ≠ v i) := by
    rw [disjoint_left]
    intro i hiK hi
    obtain ⟨-, hW, hxv⟩ := mem_filter.1 hi
    obtain ⟨-, ho, hc⟩ := mem_filter.1 hW
    exact hne ⟨i, hiK, hxv, ho, hc⟩
  have hsub : K ∪ ((bl p I e j).filter fun i => i ∈ certOut (fix I Y) x ∧ x i ≠ v i) ⊆
      bl p I e j := union_subset hKD (filter_subset _ _)
  have h3 := card_le_card hsub
  rw [card_union_of_disjoint hdis, hKc, bl_cards p I e j hj] at h3
  have h4 := hx j hj
  unfold hits at h4
  omega

/-! ### Root failure -/

/-- The decoy is queried at a vertex with few certified outgoing edges within
the first `q` queries. -/
def Fail1 (p : Params) (I : Finset ι) (q : ℕ) (pl : Player ι) (Y : CertPair ι) : Prop :=
  ∃ k < q, (((fix I Y).certCount (query pl.toStrategy (fix I Y).out k) : ℕ) : ℝ) ≤
    p.a * I.card - 2 * Real.sqrt p.n

/-- Failure at the root of a node, in terms of the decoy `w.1`, the blocks given
by `w.2.1` and the target `w.2.2` only: among the first `q` queries of the
player against the decoy, one has few certified outgoing edges, or has fewer
than `m` certified outgoing coordinates disagreeing with the target in some
block. -/
def Fail (p : Params) (I : Finset ι) (q : ℕ) (pl : Player ι)
    (w : CertPair ι × ((ℕ → Finset ι) × Vertex ι)) : Prop :=
  ∃ k < q, ((((fix I w.1).certCount (query pl.toStrategy (fix I w.1).out k) : ℕ) : ℝ) ≤
      p.a * I.card - 2 * Real.sqrt p.n ∨
    ∃ j < I.card / p.blockSize,
      hits (bl p I w.2.1 j) (certOut (fix I w.1) (query pl.toStrategy (fix I w.1).out k))
        (query pl.toStrategy (fix I w.1).out k) w.2.2 < p.m)

/-- The failure probability at one node. -/
noncomputable def eps (pr : ℝ) (q n m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal pr + q * (n * ENNReal.ofReal (Real.exp (-((m : ℝ) / 12))))

theorem eps_ne_top (pr : ℝ) (q n m : ℕ) : eps pr q n m ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)⟩

theorem card_pos_of_not_leaf (p : Params) (hp : p.Good) (I : Finset ι)
    (hnl : ¬((I.card : ℝ) < 8 * Real.sqrt p.n / p.a)) : 1 ≤ I.card := by
  rw [not_lt] at hnl
  have hn : (0 : ℝ) < p.n := by exact_mod_cast (by have := hp.hn; omega : 0 < p.n)
  have hs : 0 < Real.sqrt p.n := Real.sqrt_pos.2 hn
  have ha := hp.ha
  have : (0 : ℝ) < I.card := lt_of_lt_of_le (by positivity) hnl
  exact_mod_cast this

/-- The claim in the proof of Lemma 13, in the form used here: at a non-leaf
node, the failure event (one of the first `q` queries against the sample `A` of
line 4 has at most `a|I| - 2√n` certified outgoing edges, or has fewer than `m`
certified outgoing edges pointing towards `v` in some block) has probability at
most `p + q n e^{-m/12}`. The first summand is the hardness of the distribution
of `A`; the second is the concentration bound with a union bound over the
queries and the blocks. -/
theorem root_fail (p : Params) (hp : p.Good) (I : Finset ι) (n q : ℕ) (pr : ℝ)
    (hIn : I.card ≤ n) (hnl : ¬((I.card : ℝ) < 8 * Real.sqrt p.n / p.a))
    (μ : PMF (CertPair ι)) (hμ : IsHard I μ q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (pl : Player ι) :
    Prob (indep μ (rnd p I)) (Fail p I q pl) ≤ eps pr q n p.m := by
  classical
  have hIpos : 0 < I.card := card_pos_of_not_leaf p hp I hnl
  have ha := hp.ha
  rw [not_lt, div_le_iff₀ ha] at hnl
  have hm0 : (0 : ℝ) ≤ p.m := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ Real.sqrt p.n := Real.sqrt_nonneg _
  have hY : ∀ Y, Prob (rnd p I) (fun ev => Fail p I q pl (Y, ev)) ≤
      (if Fail1 p I q pl Y then 1 else 0) +
        (q : ℝ≥0∞) * (n * ENNReal.ofReal (Real.exp (-((p.m : ℝ) / 12)))) := by
    intro Y
    by_cases h1 : Fail1 p I q pl Y
    · simp only [h1, ite_true]
      exact (prob_le_one _ _).trans le_self_add
    · simp only [h1, ite_false, zero_add]
      refine (prob_mono (F := fun ev => ∃ k < q, ∃ j < I.card / p.blockSize,
        hits (bl p I ev.1 j) (certOut (fix I Y) (query pl.toStrategy (fix I Y).out k))
          (query pl.toStrategy (fix I Y).out k) ev.2 < p.m) ?_).trans ?_
      · rintro ev ⟨k, hk, h | h⟩
        · exact absurd ⟨k, hk, h⟩ h1
        · exact ⟨k, hk, h⟩
      · refine prob_exists_lt _ _ _ q fun k hk => ?_
        refine (prob_exists_lt _ _ _ (I.card / p.blockSize) fun j hj => ?_).trans
          (mul_le_mul' (Nat.cast_le.2 ((Nat.div_le_self _ _).trans hIn)) le_rfl)
        have hcert : ¬((((fix I Y).certCount (query pl.toStrategy (fix I Y).out k) : ℕ) : ℝ) ≤
            p.a * I.card - 2 * Real.sqrt p.n) := fun h => h1 ⟨k, hk, h⟩
        rw [not_le] at hcert
        refine (le_of_eq (prob_congr_supp fun ev hev => ?_)).trans
          (block_prob I p.blockSize (I.card / p.blockSize) j hj (Nat.div_mul_le_self _ _)
            (certOut (fix I Y) (query pl.toStrategy (fix I Y).out k)) ?_
            (query pl.toStrategy (fix I Y).out k) p.m hIpos ?_)
        · have hev' : ev ∈ (indep (seqBlocks p.blockSize (I.card / p.blockSize) I)
              (unif (Vertex ι))).support := hev
          rw [bl_eq (seqBlocks_support _ _ _ (Nat.div_mul_le_self _ _) _
            (indep_support_fst hev'))]
        · intro i hi
          by_contra hiI
          have := (mem_filter.1 hi).2.1
          rw [(fix_cfr I Y).good.out_off _ i hiI] at this
          exact absurd this (by simp)
        · have hW : ((certOut (fix I Y) (query pl.toStrategy (fix I Y).out k)).card : ℝ) =
              (((fix I Y).certCount (query pl.toStrategy (fix I Y).out k) : ℕ) : ℝ) := rfl
          rw [hW]
          have hd0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
          have hℓ0 : (0 : ℝ) ≤ p.blockSize := Nat.cast_nonneg _
          have h1 : p.a * I.card / 2 ≤
              (((fix I Y).certCount (query pl.toStrategy (fix I Y).out k) : ℕ) : ℝ) := by
            linarith
          have e : (p.blockSize : ℝ) * (p.a * I.card / 2) = 4 * p.m * I.card := by
            have := hp.slope
            linear_combination (4 * (I.card : ℝ)) * this
          have := mul_le_mul_of_nonneg_left h1 hℓ0
          nlinarith [mul_nonneg hm0 hd0]
  have hF1 : Prob μ (Fail1 p I q pl) ≤ ENNReal.ofReal pr := by
    have : Prob μ (Fail1 p I q pl) = Prob μ (fun P => ∃ k < q,
        ((P.certCount (query pl.toStrategy P.out k) : ℕ) : ℝ) ≤
          p.a * I.card - 2 * Real.sqrt p.n) :=
      prob_congr_supp fun Y hY => by unfold Fail1; rw [fix_eq (hμ.1 Y hY)]
    rw [this]
    exact hμ.2 _
  rw [prob_indep']
  calc ∑' Y, μ Y * Prob (rnd p I) (fun ev => Fail p I q pl (Y, ev))
      ≤ ∑' Y, μ Y * ((if Fail1 p I q pl Y then 1 else 0) +
          (q : ℝ≥0∞) * (n * ENNReal.ofReal (Real.exp (-((p.m : ℝ) / 12))))) :=
        ENNReal.tsum_le_tsum fun Y => mul_le_mul' le_rfl (hY Y)
    _ = Expect μ (fun Y => (if Fail1 p I q pl Y then 1 else 0) +
          (q : ℝ≥0∞) * (n * ENNReal.ofReal (Real.exp (-((p.m : ℝ) / 12))))) := rfl
    _ = Prob μ (Fail1 p I q pl) +
          (q : ℝ≥0∞) * (n * ENNReal.ofReal (Real.exp (-((p.m : ℝ) / 12)))) := by
        rw [expect_add, expect_const, ← prob_eq_expect]
    _ ≤ _ := add_le_add hF1 le_rfl

/-! ### Traces at a node -/

/-- `x` is routed to child `j`. -/
noncomputable def Rt (p : Params) (I : Finset ι) (e : ℕ → Finset ι) (v : Vertex ι) (j : ℕ)
    (x : Vertex ι) : Bool :=
  routeOf p.m v (I.card / p.blockSize) (bl p I e) x == some j

/-- The queries of the player against the node. -/
noncomputable def tr (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (pl : Player ι) (N : ℕ) (C : ℕ → CertPair ι) : List (Vertex ι) :=
  go pl (nodeOf p I Y e v C).out N []

/-- The player derived for child `j`: it knows everything but the pair of child `j`. -/
noncomputable def der (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (pl : Player ι) (N : ℕ) (C : ℕ → CertPair ι) (j : ℕ) : Player ι :=
  sim pl (Rt p I e v j) (fun b x => mix (blocksUpTo (bl p I e) j) v x b)
    (nodeOf p I Y e v (Function.update C j dummy)).out N []

theorem node_sim (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) (pl : Player ι) (N : ℕ)
    (C : ℕ → CertPair ι) (j : ℕ) (c : CertPair ι) :
    (tr p I Y e v pl N (Function.update C j c)).filter (Rt p I e v j) =
      go (der p I Y e v pl N C j) (fix (I \ blocksUpTo (bl p I e) j) c).out N [] := by
  unfold tr der
  refine (sim_trace pl _ _ _ _ _ (fun x => ?_) N [] N le_rfl).symm
  split_ifs with hR
  · have hr : routeOf p.m v (I.card / p.blockSize) (bl p I e) x = some j := by
      simpa [Rt] using hR
    rw [(node_close p I Y e v hm hml _ hr).2.1]
    unfold kid
    rw [Function.update_self]
  · refine node_out_congr p I Y e v hm hml (fun j' hj' => ?_) (by simpa [Rt] using hR)
    rw [Function.update_of_ne hj', Function.update_of_ne hj']

theorem node_sum (p : Params) (I : Finset ι) (hm : 1 ≤ p.m) (hml : p.m ≤ p.blockSize) (q : ℕ)
    (pl : Player ι) (Y : CertPair ι) (e : ℕ → Finset ι) (v : Vertex ι)
    (hF : ¬Fail p I q pl (Y, e, v)) (C : ℕ → CertPair ι) (N : ℕ) :
    ∑ j ∈ range (I.card / p.blockSize), ((tr p I Y e v pl N C).filter (Rt p I e v j)).length ≤
      (tr p I Y e v pl N C).length - q := by
  unfold Fail at hF
  dsimp only at hF
  have hG : ∀ x, (∀ j < I.card / p.blockSize,
      p.m ≤ hits (bl p I e j) (certOut (fix I Y) x) x v) →
      (nodeOf p I Y e v C).out x = (fix I Y).out x :=
    fun x hx => (node_good p I Y e v hm hml C hx).2
  have hq : ∀ k < q, ∀ j < I.card / p.blockSize,
      p.m ≤ hits (bl p I e j) (certOut (fix I Y) (query pl.toStrategy (fix I Y).out k))
        (query pl.toStrategy (fix I Y).out k) v := by
    intro k hk j hj
    by_contra hlt
    exact hF ⟨k, hk, Or.inr ⟨j, hj, not_le.1 hlt⟩⟩
  have hpre := go_prefix pl (fun x => ∀ j < I.card / p.blockSize,
      p.m ≤ hits (bl p I e j) (certOut (fix I Y) x) x v) _ _ hG q hq N 0
  refine (sum_routes (routeOf p.m v (I.card / p.blockSize) (bl p I e)) _ _).trans
    (filter_prefix _ _ q fun i hi x hx => ?_)
  have := hpre i x (by omega) hx
  change (routeOf p.m v (I.card / p.blockSize) (bl p I e) x).isSome = false
  rw [(node_good p I Y e v hm hml C this).1]; rfl

/-! ### The sampler -/

open Classical in
/-- Replace an outcome tree whose pair is outside `R(I)` by a leaf. Trees drawn
from the distributions below have their pair in `R(I)`, so this changes nothing
on their support; it makes the node construction total. -/
noncomputable def fixT (p : Params) (I : Finset ι) (T : Tree ι) : Tree ι :=
  if CFR I (T.pair p I) then T else Tree.leaf (fun _ => false)

theorem fixT_pair (p : Params) (I : Finset ι) (T : Tree ι) :
    (fixT p I T).pair p I = fix I (T.pair p I) := by
  unfold fixT fix
  split_ifs with h
  · rfl
  · rw [Tree.pair]

theorem fixT_eq {p : Params} {I : Finset ι} {T : Tree ι} (h : CFR I (T.pair p I)) :
    fixT p I T = T := by
  simp [fixT, h]

/-- The outcome tree of a node with decoy `Y`, enumeration `e` giving the
blocks, target `v` and child outcomes `Ct`. -/
noncomputable def nodeT (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (Ct : ℕ → Tree ι) : Tree ι :=
  Tree.node v (decoy p I Y e v) (I.card / p.blockSize) (bl p I e)
    (fun j => fixT p (I \ blocksUpTo (bl p I e) j) (Ct j))

/-- The pairs returned by the children. -/
noncomputable def pairs (p : Params) (I : Finset ι) (e : ℕ → Finset ι) (Ct : ℕ → Tree ι) :
    ℕ → CertPair ι :=
  fun j => (Ct j).pair p (I \ blocksUpTo (bl p I e) j)

theorem nodeT_pair (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (Ct : ℕ → Tree ι) :
    (nodeT p I Y e v Ct).pair p I = nodeOf p I Y e v (pairs p I e Ct) := by
  have hk : (fun j => (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).pair p
      (I \ blocksUpTo (bl p I e) j)) = kid I (bl p I e) (pairs p I e Ct) := by
    funext j
    exact fixT_pair p _ _
  unfold nodeT nodeOf
  rw [Tree.pair_node, hk]

theorem pairs_update (p : Params) (I : Finset ι) (e : ℕ → Finset ι) (Ct : ℕ → Tree ι)
    (j : ℕ) (c : Tree ι) :
    pairs p I e (Function.update Ct j c) =
      Function.update (pairs p I e Ct) j (c.pair p (I \ blocksUpTo (bl p I e) j)) := by
  funext j'
  unfold pairs
  by_cases h : j' = j
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- A vertex whose route below a node uses `r + 1` child edges is routed to a
child, below which its route uses `r` child edges. -/
theorem nodeT_deep (p : Params) (I : Finset ι) (Y : CertPair ι) (e : ℕ → Finset ι)
    (v : Vertex ι) (Ct : ℕ → Tree ι) {x : Vertex ι} {r : ℕ}
    (h : r + 1 ≤ (nodeT p I Y e v Ct).routeLength p x) :
    ∃ j, routeOf p.m v (I.card / p.blockSize) (bl p I e) x = some j ∧ r ≤ (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).routeLength p x := by
  unfold nodeT at h
  rw [Tree.routeLength] at h
  unfold routeOf
  split at h
  · omega
  · rename_i j heq
    exact ⟨j, heq, by omega⟩

open Classical in
/-- The distribution of the outcome tree of `Sample_k(I, h)` for one
amplification round with remaining depth `r = m - h`, given the hard
distributions `H` of the previous round: a leaf has a uniform target; an
internal node draws the decoy from `H I`, the blocks one after another as on line 6, a uniform target, and the children independently. -/
noncomputable def sampT (p : Params) (H : Finset ι → PMF (CertPair ι)) :
    ℕ → Finset ι → PMF (Tree ι)
  | 0, _ => (unif (Vertex ι)).map Tree.leaf
  | r + 1, I =>
    if (I.card : ℝ) < 8 * Real.sqrt p.n / p.a then (unif (Vertex ι)).map Tree.leaf
    else
      (indep (H I) (rnd p I)).bind fun w =>
        (prodPMF (fun j => sampT p H r (I \ blocksUpTo (bl p I w.2.1) j))
          (Tree.leaf fun _ => false) (I.card / p.blockSize)).map (nodeT p I w.1 w.2.1 w.2.2)

/-- The output distribution of `Sample_k(I, h)`: the pair of the outcome tree. -/
noncomputable def samp (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι) :
    PMF (CertPair ι) :=
  (sampT p H r I).map fun T => T.pair p I

/-- The joint distribution of the children of a node. -/
noncomputable def kappa (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι)
    (e : ℕ → Finset ι) : PMF (ℕ → Tree ι) :=
  prodPMF (fun j => sampT p H r (I \ blocksUpTo (bl p I e) j)) (Tree.leaf fun _ => false)
    (I.card / p.blockSize)

theorem sampT_succ (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι)
    (hnl : ¬((I.card : ℝ) < 8 * Real.sqrt p.n / p.a)) :
    sampT p H (r + 1) I =
      (indep (H I) (rnd p I)).bind fun w =>
        (kappa p H r I w.2.1).map (nodeT p I w.1 w.2.1 w.2.2) := by
  rw [sampT]
  simp only [hnl, ite_false]
  rfl

theorem kappa_coord (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι)
    (e : ℕ → Finset ι) (j : ℕ) (hj : j < I.card / p.blockSize) (f : (ℕ → Tree ι) → ℝ≥0∞) :
    Expect (kappa p H r I e) f =
      Expect (kappa p H r I e) (fun C =>
        Expect (sampT p H r (I \ blocksUpTo (bl p I e) j))
          (fun c => f (Function.update C j c))) :=
  expect_prod_coord _ _ _ j hj f

theorem sampT_cfr (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι) :
    ∀ T ∈ (sampT p H r I).support, CFR I (T.pair p I) := by
  intro T hT
  have leaf : ∀ T ∈ ((unif (Vertex ι)).map Tree.leaf).support, CFR I (T.pair p I) := by
    intro T hT
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
    rw [Tree.pair]
    exact CFR.uniform I v
  cases r with
  | zero => rw [sampT] at hT; exact leaf T hT
  | succ r =>
    rw [sampT] at hT
    split_ifs at hT with h
    · exact leaf T hT
    · obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hT
      obtain ⟨C, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
      rw [nodeT_pair]
      exact nodePair_cfr (node_hyp p I w.1 w.2.1 w.2.2 _)

theorem samp_cfr (p : Params) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) (I : Finset ι) :
    ∀ P ∈ (samp p H r I).support, CFR I P := by
  intro P hP
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hP
  exact sampT_cfr p H r I T hT

/-- The sampled trees are outcomes of the pseudocode in the sense of `Tree.Valid`. -/
theorem sampT_valid (p : Params) (hp : p.Good) (H : Finset ι → PMF (CertPair ι)) :
    ∀ (r : ℕ) (I : Finset ι) (h : ℕ), h + r = p.m →
      ∀ T ∈ (sampT p H r I).support, T.Valid p I h
  | 0, I, h, hh, T, hT => by
    rw [sampT] at hT
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
    rw [Tree.Valid]
    exact Or.inl (by omega)
  | r + 1, I, h, hh, T, hT => by
    rw [sampT] at hT
    split_ifs at hT with hl
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
      rw [Tree.Valid]
      exact Or.inr hl
    · obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hT
      obtain ⟨C, hC, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
      have H' := node_hyp p I w.1 w.2.1 w.2.2 (pairs p I w.2.1 C)
      unfold nodeT
      rw [Tree.Valid]
      refine ⟨?_, (hp.numChildren_eq I).symm, fun j hj => ⟨bl_subset p I w.2.1 j hj, bl_cards p I w.2.1 j hj⟩, bl_disj p I w.2.1,
        H'.hA, H'.faces, fun j hj => ?_⟩
      · intro hL
        rcases hL with e | e
        · omega
        · exact hl e
      · have hc := prod_support _ _ _ C hC j hj
        rw [fixT_eq (sampT_cfr p H r _ _ hc)]
        exact sampT_valid p hp H r _ (h + 1) (by omega) _ hc

/-! ### The induction -/

/-- The statement proved by induction on the remaining depth `r`: a player that
makes at most `r q` queries queries a vertex whose route uses `r` child edges
with probability at most the expected potential. -/
def ClaimAt (p : Params) (n q : ℕ) (pr : ℝ) (H : Finset ι → PMF (CertPair ι)) (r : ℕ) : Prop :=
  ∀ (I : Finset ι), I.card ≤ n → ∀ (pl : Player ι) (N : ℕ),
    (∀ P : CertPair ι, CFR I P → (go pl P.out N []).length ≤ r * q) →
    Prob (sampT p H r I) (fun T => ∃ x ∈ go pl (T.pair p I).out N [],
        r ≤ T.routeLength p x) ≤
      Expect (sampT p H r I)
        (fun T => W (eps pr q n p.m) n q (go pl (T.pair p I).out N []).length)

open Classical in
theorem node_step (p : Params) (n q : ℕ) (pr : ℝ) (H : Finset ι → PMF (CertPair ι))
    (hp : p.Good) (hq : 1 ≤ q) (r : ℕ)
    (ih : ClaimAt p n q pr H r) (I : Finset ι) (hIn : I.card ≤ n) (pl : Player ι) (N : ℕ)
    (hne : ∀ f : Vertex ι → Answer ι, (go pl f N []).length ≠ 0)
    (hbud : ∀ P : CertPair ι, CFR I P → (go pl P.out N []).length ≤ (r + 1) * q)
    (Y : CertPair ι) (e : ℕ → Finset ι) (v : Vertex ι) :
    Expect (kappa p H r I e) (fun Ct =>
        if (∃ x ∈ tr p I Y e v pl N (pairs p I e Ct),
          r + 1 ≤ (nodeT p I Y e v Ct).routeLength p x) then 1 else 0) +
        eps pr q n p.m ≤
      (if Fail p I q pl (Y, e, v) then 1 else 0) +
        Expect (kappa p H r I e) (fun Ct =>
          W (eps pr q n p.m) n q (tr p I Y e v pl N (pairs p I e Ct)).length) := by
  have hml := hp.m_le_blockSize
  have hm := hp.m_pos
  by_cases hF : Fail p I q pl (Y, e, v)
  · simp only [hF, ite_true]
    refine add_le_add ?_ ?_
    · calc _ ≤ Expect (kappa p H r I e) (fun _ => 1) :=
            expect_mono fun C => by split_ifs <;> simp
        _ = 1 := expect_const _ _
    · calc eps pr q n p.m = Expect (kappa p H r I e) (fun _ => eps pr q n p.m) :=
            (expect_const _ _).symm
        _ ≤ _ := expect_mono fun C => W_ge_eps _ _ _ _ (hne _)
  · simp only [hF, ite_false, zero_add]
    have h1 : ∀ Ct : ℕ → Tree ι,
        (if (∃ x ∈ tr p I Y e v pl N (pairs p I e Ct),
          r + 1 ≤ (nodeT p I Y e v Ct).routeLength p x) then (1 : ℝ≥0∞) else 0) ≤
        ∑ j ∈ range (I.card / p.blockSize),
          (if (∃ x ∈ (tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j),
            r ≤ (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).routeLength p x) then (1 : ℝ≥0∞) else 0) := by
      intro Ct
      split_ifs with hb
      · obtain ⟨x, hx, hd⟩ := hb
        obtain ⟨j, hr, hd'⟩ := nodeT_deep p I Y e v Ct hd
        have hj := (node_close p I Y e v hm hml (pairs p I e Ct) hr).1
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (mem_range.2 hj))
        have hbj : ∃ x ∈ (tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j),
            r ≤ (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).routeLength p x :=
          ⟨x, List.mem_filter.2 ⟨hx, by simp [Rt, hr]⟩, hd'⟩
        simp only [hbj, ite_true, le_refl]
      · exact zero_le
    have h2 : ∀ j < I.card / p.blockSize,
        Expect (kappa p H r I e) (fun Ct =>
          if (∃ x ∈ (tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j),
            r ≤ (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).routeLength p x) then (1 : ℝ≥0∞) else 0) ≤
        Expect (kappa p H r I e) (fun Ct =>
          W (eps pr q n p.m) n q ((tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j)).length) := by
      intro j hj
      refine le_trans (le_of_eq (kappa_coord p H r I e j hj _))
        (le_trans (expect_mono fun Ct => ?_) (le_of_eq (kappa_coord p H r I e j hj _).symm))
      have key : ∀ c ∈ (sampT p H r (I \ blocksUpTo (bl p I e) j)).support,
          (tr p I Y e v pl N (pairs p I e (Function.update Ct j c))).filter (Rt p I e v j) =
            go (der p I Y e v pl N (pairs p I e Ct) j) (c.pair p (I \ blocksUpTo (bl p I e) j)).out N [] ∧
          fixT p (I \ blocksUpTo (bl p I e) j) (Function.update Ct j c j) = c := by
        intro c hc
        have hcfr := sampT_cfr p H r _ c hc
        refine ⟨?_, ?_⟩
        · have := node_sim p I Y e v hm hml pl N (pairs p I e Ct) j (c.pair p (I \ blocksUpTo (bl p I e) j))
          rw [fix_eq hcfr] at this
          rw [pairs_update]
          exact this
        · rw [Function.update_self, fixT_eq hcfr]
      have hI' : (I \ blocksUpTo (bl p I e) j).card ≤ n :=
        (card_le_card sdiff_subset).trans hIn
      have hbud' : ∀ c : CertPair ι, CFR (I \ blocksUpTo (bl p I e) j) c →
          (go (der p I Y e v pl N (pairs p I e Ct) j) c.out N []).length ≤ r * q := by
        intro c hc
        have h1 := node_sim p I Y e v hm hml pl N (pairs p I e Ct) j c
        rw [fix_eq hc] at h1
        rw [← h1]
        have h2 := node_sum p I hm hml q pl Y e v hF
          (Function.update (pairs p I e Ct) j c) N
        have h3 := Finset.single_le_sum (f := fun i => ((tr p I Y e v pl N
          (Function.update (pairs p I e Ct) j c)).filter (Rt p I e v i)).length)
          (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
        have h4 := hbud _ (nodePair_cfr
          (node_hyp p I Y e v (Function.update (pairs p I e Ct) j c)))
        have h5 : (tr p I Y e v pl N (Function.update (pairs p I e Ct) j c)).length ≤
            (r + 1) * q := h4
        have h6 : (r + 1) * q = r * q + q := add_one_mul r q
        have h3' : ((tr p I Y e v pl N (Function.update (pairs p I e Ct) j c)).filter
              (Rt p I e v j)).length ≤
            ∑ i ∈ range (I.card / p.blockSize),
              ((tr p I Y e v pl N (Function.update (pairs p I e Ct) j c)).filter
                (Rt p I e v i)).length := h3
        omega
      have hih := ih (I \ blocksUpTo (bl p I e) j) hI' (der p I Y e v pl N (pairs p I e Ct) j) N hbud'
      rw [prob_eq_expect] at hih
      calc _ = Expect (sampT p H r (I \ blocksUpTo (bl p I e) j)) (fun c =>
            if (∃ x ∈ go (der p I Y e v pl N (pairs p I e Ct) j) (c.pair p (I \ blocksUpTo (bl p I e) j)).out N [],
              r ≤ c.routeLength p x) then (1 : ℝ≥0∞) else 0) :=
            expect_congr_supp fun c hc => by
              obtain ⟨k1, k2⟩ := key c hc
              simp only [k1, k2]
        _ ≤ _ := hih
        _ = _ := expect_congr_supp fun c hc => by simp only [(key c hc).1]
    have h3 : ∀ Ct : ℕ → Tree ι,
        eps pr q n p.m + ∑ j ∈ range (I.card / p.blockSize),
          W (eps pr q n p.m) n q ((tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j)).length ≤
        W (eps pr q n p.m) n q (tr p I Y e v pl N (pairs p I e Ct)).length := fun Ct =>
      W_sum _ (fun j => ((tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j)).length) _ n q _ hq
        ((Nat.div_le_self _ _).trans hIn) (hne _)
        (node_sum p I hm hml q pl Y e v hF (pairs p I e Ct) N)
    calc _ ≤ Expect (kappa p H r I e) (fun Ct => ∑ j ∈ range (I.card / p.blockSize),
            (if (∃ x ∈ (tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j),
              r ≤ (fixT p (I \ blocksUpTo (bl p I e) j) (Ct j)).routeLength p x) then (1 : ℝ≥0∞) else 0)) + eps pr q n p.m :=
          add_le_add (expect_mono h1) le_rfl
      _ ≤ (∑ j ∈ range (I.card / p.blockSize), Expect (kappa p H r I e) (fun Ct =>
            W (eps pr q n p.m) n q ((tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j)).length)) +
            eps pr q n p.m := by
          rw [expect_sum]
          exact add_le_add (sum_le_sum fun j hj => h2 j (mem_range.1 hj)) le_rfl
      _ = Expect (kappa p H r I e) (fun Ct => eps pr q n p.m + ∑ j ∈ range (I.card / p.blockSize),
            W (eps pr q n p.m) n q ((tr p I Y e v pl N (pairs p I e Ct)).filter (Rt p I e v j)).length) := by
          rw [expect_add, expect_const, expect_sum, add_comm]
      _ ≤ _ := expect_mono h3

theorem claim_node (p : Params) (n q : ℕ) (pr : ℝ) (H : Finset ι → PMF (CertPair ι))
    (hp : p.Good) (hq : 1 ≤ q)
    (hH : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      IsHard I (H I) q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (r : ℕ) (ih : ClaimAt p n q pr H r) (I : Finset ι) (hIn : I.card ≤ n) (pl : Player ι)
    (N : ℕ) (hleaf : ¬((I.card : ℝ) < 8 * Real.sqrt p.n / p.a))
    (hne : ∀ f : Vertex ι → Answer ι, (go pl f N []).length ≠ 0)
    (hbud : ∀ P : CertPair ι, CFR I P → (go pl P.out N []).length ≤ (r + 1) * q) :
    Prob (sampT p H (r + 1) I) (fun T => ∃ x ∈ go pl (T.pair p I).out N [],
        r + 1 ≤ T.routeLength p x) ≤
      Expect (sampT p H (r + 1) I)
        (fun T => W (eps pr q n p.m) n q (go pl (T.pair p I).out N []).length) := by
  classical
  have hI1 : 1 ≤ I.card := card_pos_of_not_leaf p hp I hleaf
  have e1 : Prob (sampT p H (r + 1) I) (fun T => ∃ x ∈ go pl (T.pair p I).out N [],
        r + 1 ≤ T.routeLength p x) =
      Expect (indep (H I) (rnd p I)) (fun w =>
        Expect (kappa p H r I w.2.1) (fun Ct =>
          if (∃ x ∈ tr p I w.1 w.2.1 w.2.2 pl N (pairs p I w.2.1 Ct),
            r + 1 ≤ (nodeT p I w.1 w.2.1 w.2.2 Ct).routeLength p x)
          then 1 else 0)) := by
    rw [sampT_succ p H r I hleaf, prob_eq_expect, expect_bind']
    simp only [expect_map, nodeT_pair]
    rfl
  have e2 : Expect (sampT p H (r + 1) I)
        (fun T => W (eps pr q n p.m) n q (go pl (T.pair p I).out N []).length) =
      Expect (indep (H I) (rnd p I)) (fun w =>
        Expect (kappa p H r I w.2.1) (fun Ct =>
          W (eps pr q n p.m) n q (tr p I w.1 w.2.1 w.2.2 pl N (pairs p I w.2.1 Ct)).length)) := by
    rw [sampT_succ p H r I hleaf, expect_bind']
    simp only [expect_map, nodeT_pair]
    rfl
  rw [e1, e2]
  refine ENNReal.le_of_add_le_add_right (eps_ne_top pr q n p.m) ?_
  calc _ = Expect (indep (H I) (rnd p I)) (fun w =>
          Expect (kappa p H r I w.2.1) (fun Ct =>
            if (∃ x ∈ tr p I w.1 w.2.1 w.2.2 pl N (pairs p I w.2.1 Ct),
              r + 1 ≤ (nodeT p I w.1 w.2.1 w.2.2 Ct).routeLength p x)
            then 1 else 0) + eps pr q n p.m) := by
        rw [expect_add, expect_const]
    _ ≤ Expect (indep (H I) (rnd p I)) (fun w =>
          (if Fail p I q pl w then 1 else 0) +
            Expect (kappa p H r I w.2.1) (fun Ct =>
              W (eps pr q n p.m) n q (tr p I w.1 w.2.1 w.2.2 pl N (pairs p I w.2.1 Ct)).length)) :=
        expect_mono fun w =>
          node_step p n q pr H hp hq r ih I hIn pl N hne hbud w.1 w.2.1 w.2.2
    _ = Prob (indep (H I) (rnd p I)) (Fail p I q pl) +
          Expect (indep (H I) (rnd p I)) (fun w =>
            Expect (kappa p H r I w.2.1) (fun Ct =>
              W (eps pr q n p.m) n q (tr p I w.1 w.2.1 w.2.2 pl N (pairs p I w.2.1 Ct)).length)) := by
        rw [expect_add, ← prob_eq_expect]
    _ ≤ eps pr q n p.m + _ :=
        add_le_add (root_fail p hp I n q pr hIn hleaf (H I) (hH I hI1 hIn) pl) le_rfl
    _ = _ := add_comm _ _

theorem claim (p : Params) (n q : ℕ) (pr : ℝ) (H : Finset ι → PMF (CertPair ι))
    (hp : p.Good) (hq : 1 ≤ q)
    (hH : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      IsHard I (H I) q pr (p.a * I.card - 2 * Real.sqrt p.n)) :
    ∀ r : ℕ, ClaimAt p n q pr H r := by
  classical
  intro r
  induction r with
  | zero =>
    intro I _ pl N hbud
    rw [prob_congr_supp (F := fun _ => False) fun T hT => ?_, prob_false]
    · exact zero_le
    · have h0 := hbud _ (sampT_cfr p H 0 I T hT)
      have h1 : go pl (T.pair p I).out N [] = [] := List.length_eq_zero_iff.1 (by omega)
      simp [h1]
  | succ r ih =>
    intro I hIn pl N hbud
    by_cases hleaf : (I.card : ℝ) < 8 * Real.sqrt p.n / p.a
    · rw [prob_congr_supp (F := fun _ => False) fun T hT => ?_, prob_false]
      · exact zero_le
      · rw [sampT] at hT
        simp only [hleaf, ite_true] at hT
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
        simp [Tree.routeLength]
    · by_cases hemp : ∀ f : Vertex ι → Answer ι, go pl f N [] = []
      · refine (prob_mono (F := fun _ => False) ?_).trans (by rw [prob_false]; exact zero_le)
        rintro T ⟨x, hx, -⟩
        rw [hemp] at hx
        simp at hx
      · have hne : ∀ f : Vertex ι → Answer ι, (go pl f N []).length ≠ 0 := by
          cases N with
          | zero => exact absurd (fun _ => rfl) hemp
          | succ N =>
            cases hp : pl [] with
            | none => exact absurd (fun f => go_none hp) hemp
            | some x₀ => intro f; rw [go_some hp]; simp
        exact claim_node p n q pr H hp hq hH r ih I hIn pl N hleaf hne hbud

/-- **Lemma 13** (`lem:amp-reaching-depth`): for the distribution of the
construction with the samples of line 4 drawn from `H`, every deterministic
algorithm has probability at most `2p(1 + mn)` of querying, within its first
`mq` queries, a vertex whose route has length `m`. -/
theorem deep_query (p : Params) (hp : p.Good) (q : ℕ) (pr : ℝ)
    (hpr : (q : ℝ) * p.n * Real.exp (-((p.m : ℝ) / 12)) ≤ pr)
    (H : Finset ι → PMF (CertPair ι))
    (hH : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ p.n →
      IsHard I (H I) q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (I : Finset ι) (hIn : I.card ≤ p.n) (S : Strategy ι) :
    Prob (sampT p H p.m I)
        (fun T => ∃ k < p.m * q, T.routeLength p (query S (T.pair p I).out k) = p.m) ≤
      ENNReal.ofReal (2 * pr * (1 + (p.m : ℝ) * p.n)) := by
  classical
  have hm := hp.m_pos
  have hpr0 : 0 ≤ pr := le_trans (by positivity) hpr
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    refine (prob_mono (F := fun _ => False) ?_).trans (by rw [prob_false]; exact zero_le)
    rintro T ⟨k, hk, -⟩
    simp at hk
  · have htr : ∀ f : Vertex ι → Answer ι,
        go (fun L => some (S L)) f (p.m * q) [] =
          (List.range (p.m * q)).map (fun i => query S f i) := by
      intro f
      have := go_strategy S f (p.m * q) 0
      simpa [answers] using this
    have hc := claim p p.n q pr H hp hq hH p.m I hIn
      (fun L => some (S L)) (p.m * q) (fun P _ => by rw [htr]; simp)
    refine (prob_mono ?_).trans (hc.trans ?_)
    · rintro T ⟨k, hk, he⟩
      exact ⟨query S (T.pair p I).out k,
        by rw [htr]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, he.ge⟩
    · have hlen : ∀ P : CertPair ι,
          (go (fun L => some (S L)) P.out (p.m * q) []).length = p.m * q :=
        fun P => by rw [htr]; simp
      simp only [hlen]
      rw [expect_const]
      have hmq : p.m * q ≠ 0 := (Nat.mul_pos hm hq).ne'
      have hw1 : w1 p.n q (p.m * q) = 1 + p.n * p.m := by
        simp [w1, hmq, Nat.mul_div_cancel _ hq]
      have heps : eps pr q p.n p.m ≤ ENNReal.ofReal (2 * pr) := by
        unfold eps
        have e : (q : ℝ≥0∞) * (p.n * ENNReal.ofReal (Real.exp (-((p.m : ℝ) / 12)))) =
            ENNReal.ofReal (q * p.n * Real.exp (-((p.m : ℝ) / 12))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
        rw [e, two_mul, ENNReal.ofReal_add hpr0 hpr0]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hpr)
      unfold W
      rw [hw1]
      calc eps pr q p.n p.m * ((1 + p.n * p.m : ℕ) : ℝ≥0∞)
          ≤ ENNReal.ofReal (2 * pr) * ENNReal.ofReal ((1 + p.n * p.m : ℕ) : ℝ) := by
            rw [ENNReal.ofReal_natCast]; exact mul_le_mul' heps le_rfl
        _ = ENNReal.ofReal (2 * pr * ((1 + p.n * p.m : ℕ) : ℝ)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (2 * pr * (1 + (p.m : ℝ) * p.n)) := by
            congr 1; push_cast; ring

/-- Lemma 13 with the distribution of the construction hidden behind an
existential quantifier: on every coordinate set of size at most `n` there is a
distribution on outcomes of the construction with the bound of Lemma 13. -/
theorem deep_query_exists (p : Params) (hp : p.Good) (q : ℕ) (pr : ℝ)
    (hpr : (q : ℝ) * p.n * Real.exp (-((p.m : ℝ) / 12)) ≤ pr)
    (hyp : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ p.n →
      ∃ μ : PMF (CertPair ι), IsHard I μ q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (I : Finset ι) (hIn : I.card ≤ p.n) :
    ∃ τ : PMF (Tree ι), (∀ T ∈ τ.support, T.Valid p I 0) ∧
      ∀ S : Strategy ι,
        Prob τ (fun T => ∃ k < p.m * q,
            T.routeLength p (query S (T.pair p I).out k) = p.m) ≤
          ENNReal.ofReal (2 * pr * (1 + (p.m : ℝ) * p.n)) := by
  classical
  have hex : ∀ I : Finset ι, ∃ μ : PMF (CertPair ι), 1 ≤ I.card → I.card ≤ p.n →
      IsHard I μ q pr (p.a * I.card - 2 * Real.sqrt p.n) := by
    intro I
    by_cases h : 1 ≤ I.card ∧ I.card ≤ p.n
    · obtain ⟨μ, hμ⟩ := hyp I h.1 h.2
      exact ⟨μ, fun _ _ => hμ⟩
    · exact ⟨PMF.pure dummy, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose H hH using hex
  exact ⟨sampT p H p.m I, sampT_valid p hp H p.m I 0 (Nat.zero_add _),
    deep_query p hp q pr hpr H hH I hIn⟩

/-- `2(1 + mn) ≤ n²` for `n ≥ 3` and `m = ⌊n^{1/4}⌋` (last line of the proof of
Proposition 7). -/
theorem two_mul_le_sq {n : ℕ} (hn : 3 ≤ n) :
    2 * (1 + (quarterRoot n : ℝ) * n) ≤ (n : ℝ) ^ 2 := by
  have h4 := quarterRoot_pow_four_le n
  have hm := one_le_quarterRoot (by omega : 1 ≤ n)
  have key : 2 * (1 + quarterRoot n * n) ≤ n ^ 2 := by
    rcases Nat.lt_or_ge (quarterRoot n) 2 with h | h
    · have : quarterRoot n = 1 := by omega
      rw [this]; nlinarith
    · have h8 : 8 * quarterRoot n ≤ n := by
        calc 8 * quarterRoot n = 2 ^ 3 * quarterRoot n := by norm_num
          _ ≤ quarterRoot n ^ 3 * quarterRoot n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)
          _ = quarterRoot n ^ 4 := by ring
          _ ≤ n := h4
      nlinarith
  exact_mod_cast key

/-- **Proposition 7** for explicitly given hard distributions `H`, as in the
paper's proof: by Lemma 12 (`Tree.route_short`), the route of a vertex with at
most `ad/8 - 2√n` certified outgoing edges has length `m`; by Lemma 13
(`deep_query`), such a vertex is queried within the first `mq` queries with
probability at most `2p(1 + mn) ≤ n²p`. -/
theorem amplify_samp (p : Params) (hp : p.Good) (q : ℕ) (pr : ℝ)
    (hpr : (q : ℝ) * p.n * Real.exp (-((p.m : ℝ) / 12)) ≤ pr)
    (H : Finset ι → PMF (CertPair ι))
    (hH : ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ p.n →
      IsHard I (H I) q pr (p.a * I.card - 2 * Real.sqrt p.n))
    (I : Finset ι) (hIn : I.card ≤ p.n) :
    IsHard I (samp p H p.m I) (p.m * q) ((p.n : ℝ) ^ 2 * pr)
      (p.a * I.card / 8 - 2 * Real.sqrt p.n) := by
  have hpr0 : 0 ≤ pr := le_trans (by positivity) hpr
  refine ⟨samp_cfr _ H _ I, fun S => ?_⟩
  unfold samp
  rw [prob_map]
  refine (prob_mono_supp ?_).trans ((deep_query p hp q pr hpr H hH I hIn S).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · rintro T hT ⟨k, hk, hle⟩
    refine ⟨k, hk, ?_⟩
    have hV := sampT_valid p hp H p.m I 0 (Nat.zero_add _) T hT
    have hle' := Tree.route_le p T I 0 (query S (T.pair p I).out k) hV (Nat.zero_le _)
    by_contra hne
    have hlt : T.routeLength p (query S (T.pair p I).out k) < p.m := by omega
    have := Tree.route_short p hp T I hV _ hlt
    linarith
  · have := two_mul_le_sq hp.hn
    have e : (p.m : ℝ) = quarterRoot p.n := rfl
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right this hpr0]

/-- The statement of Proposition 7 (`lem:amplify`) for coordinate sets inside
the ambient type `ι`; see `MainResults.amplify`. -/
def AmplifyClaim (ι : Type*) [DecidableEq ι] [Fintype ι] : Prop :=
  ∀ (n : ℕ) (a : ℝ) (q : ℕ) (p : ℝ), 3 ≤ n → 0 < a → a ≤ 1 → (∃ c : ℕ, 1 / a = c) →
    (q : ℝ) * n * Real.exp (-((quarterRoot n : ℝ) / 12)) ≤ p →
    (∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      ∃ μ : PMF (CertPair ι), IsHard I μ q p (a * I.card - 2 * Real.sqrt n)) →
    ∀ I : Finset ι, 1 ≤ I.card → I.card ≤ n →
      ∃ μ : PMF (CertPair ι),
        IsHard I μ (quarterRoot n * q) ((n : ℝ) ^ 2 * p)
          (a * I.card / 8 - 2 * Real.sqrt n)

/-- **Proposition 7** (`lem:amplify`). -/
theorem amplify_claim : AmplifyClaim ι := by
  classical
  intro n a q pr hn ha ha1 hinv hp hyp I _ hIn
  have hex : ∀ I : Finset ι, ∃ μ : PMF (CertPair ι), 1 ≤ I.card → I.card ≤ n →
      IsHard I μ q pr (a * I.card - 2 * Real.sqrt n) := by
    intro I
    by_cases h : 1 ≤ I.card ∧ I.card ≤ n
    · obtain ⟨μ, hμ⟩ := hyp I h.1 h.2
      exact ⟨μ, fun _ _ => hμ⟩
    · exact ⟨PMF.pure dummy, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose H hH using hex
  exact ⟨_, amplify_samp ⟨n, a⟩ ⟨hn, ha, ha1, hinv⟩ q pr hp H hH I hIn⟩

end USOsuperpolynomial
