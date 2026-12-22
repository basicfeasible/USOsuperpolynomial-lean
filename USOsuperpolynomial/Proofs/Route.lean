module

public import USOsuperpolynomial.Proofs.Node
public import USOsuperpolynomial.Proofs.Estimates

/-! The construction of Section 5 for one outcome of the random choices:
Observation 9 (the certified USO assigned to a node is in the family),
Lemma 11 (`lem:node-pair`, the certified USO at a non-leaf node) and Lemma 12
(`lem:route-tree`, certified outgoing edges along a route). -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

open CertPair

theorem find_range_none {P : ℕ → Bool} {g : ℕ} (h : (List.range g).find? P = none) :
    ∀ j < g, P j = false := by
  intro j hj
  have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
  simpa using this

theorem find_range_some {P : ℕ → Bool} : ∀ {g j : ℕ}, (List.range g).find? P = some j →
    j < g ∧ P j = true ∧ ∀ j' < j, P j' = false
  | 0, j, h => by simp at h
  | g + 1, j, h => by
    rw [List.range_succ, List.find?_append] at h
    cases hr : (List.range g).find? P with
    | some j0 =>
      rw [hr] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, h3⟩ := find_range_some hr
      exact ⟨by omega, h2, h3⟩
    | none =>
      rw [hr] at h
      simp only [Option.none_or] at h
      by_cases hg : P g = true
      · simp only [List.find?_cons, hg, Option.some.injEq] at h
        subst h
        exact ⟨by omega, hg, find_range_none hr⟩
      · simp [List.find?_cons, hg] at h

namespace Params

/-- The standing assumptions of Proposition 7 and Section 5 on `n` and `a`:
`n ≥ 3` and `a ∈ (0, 1]` with `1/a ∈ ℕ`. -/
structure Good (p : Params) : Prop where
  hn : 3 ≤ p.n
  ha : 0 < p.a
  ha1 : p.a ≤ 1
  hinv : ∃ c : ℕ, 1 / p.a = c

namespace Good

variable {p : Params} (hp : p.Good)
include hp

theorem m_pos : 1 ≤ p.m := one_le_quarterRoot (by have := hp.hn; omega)

theorem m_sq_le : (p.m : ℝ) ^ 2 ≤ Real.sqrt p.n := quarterRoot_sq_le_sqrt p.n

theorem m_le_sqrt : (p.m : ℝ) ≤ Real.sqrt p.n := by
  have h1 : (1 : ℝ) ≤ p.m := by exact_mod_cast hp.m_pos
  have := hp.m_sq_le
  nlinarith

/-- `a = 1/c` for a positive integer `c`, and the block size is `8mc`. -/
theorem exists_inv : ∃ c : ℕ, 1 ≤ c ∧ p.a = 1 / (c : ℝ) ∧ p.blockSize = 8 * p.m * c := by
  obtain ⟨c, hc⟩ := hp.hinv
  have ha := hp.ha
  have hcpos : (0 : ℝ) < c := by rw [← hc]; positivity
  have ha' : p.a = 1 / (c : ℝ) := by
    rw [← hc]; field_simp
  refine ⟨c, by exact_mod_cast hcpos, ha', ?_⟩
  unfold Params.blockSize
  have : 8 * (p.m : ℝ) / p.a = ((8 * p.m * c : ℕ) : ℝ) := by
    rw [ha']; push_cast; field_simp
  rw [this, Nat.floor_natCast]

theorem blockSize_eq : (p.blockSize : ℝ) = 8 * p.m / p.a := by
  obtain ⟨c, hc, ha', hb⟩ := hp.exists_inv
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  rw [hb, ha']; push_cast; field_simp

/-- Every block accounts for exactly `m` in the bound `a|I|/8`. -/
theorem slope : p.a * (p.blockSize : ℝ) / 8 = p.m := by
  have ha := hp.ha
  rw [hp.blockSize_eq]; field_simp

theorem m_le_blockSize : p.m ≤ p.blockSize := by
  have ha := hp.ha
  have ha1 := hp.ha1
  have h : (p.m : ℝ) ≤ p.blockSize := by
    rw [hp.blockSize_eq, le_div_iff₀ ha]
    nlinarith [(Nat.cast_nonneg p.m : (0 : ℝ) ≤ p.m)]
  exact_mod_cast h

theorem blockSize_pos : 0 < p.blockSize := lt_of_lt_of_le hp.m_pos hp.m_le_blockSize

/-- `k = ⌊a|I|/(8m)⌋` is the number of blocks of size `8m/a` that fit into `I`. -/
theorem numChildren_eq {ι : Type*} (I : Finset ι) : p.numChildren I = I.card / p.blockSize := by
  obtain ⟨c, hc, ha', hb⟩ := hp.exists_inv
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hm : (0 : ℝ) < p.m := by exact_mod_cast hp.m_pos
  unfold Params.numChildren
  have : p.a * (I.card : ℝ) / (8 * (p.m : ℝ)) = (I.card : ℝ) / ((8 * p.m * c : ℕ) : ℝ) := by
    rw [ha']; push_cast; field_simp
  rw [this, Nat.floor_div_eq_div, hb]

end Good

end Params

theorem card_biUnion_blocks_ge {D t : ℕ → Finset ι} {g n m : ℕ}
    (disj : ∀ j < g, ∀ j' < j, Disjoint (D j') (D j)) (hn : n ≤ g)
    (ht : ∀ j < n, t j ⊆ D j) (hm : ∀ j < n, m ≤ (t j).card) :
    n * m ≤ ((Finset.range n).biUnion t).card := by
  rw [Finset.card_biUnion]
  · calc n * m = ∑ _j ∈ Finset.range n, m := by simp
      _ ≤ ∑ j ∈ Finset.range n, (t j).card :=
        Finset.sum_le_sum fun j hj => hm j (Finset.mem_range.1 hj)
  · intro a ha b hb hab
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact Finset.disjoint_of_subset_left (ht a ha')
        (Finset.disjoint_of_subset_right (ht b hb') (disj b (by omega) a h))
    · exact Finset.disjoint_of_subset_left (ht a ha')
        (Finset.disjoint_of_subset_right (ht b hb') (disj a (by omega) b h).symm)

theorem card_blocksUpTo {D : ℕ → Finset ι} {g ℓ j : ℕ}
    (disj : ∀ j < g, ∀ j' < j, Disjoint (D j') (D j)) (hj : j < g)
    (hcard : ∀ j < g, (D j).card = ℓ) : (blocksUpTo D j).card = (j + 1) * ℓ := by
  unfold blocksUpTo
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun a ha => hcard a (by have := Finset.mem_range.1 ha; omega))]
    simp
  · intro a ha b hb hab
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact disj b (by omega) a h
    · exact (disj a (by omega) b h).symm

section Count

variable [Fintype ι]

/-- Counting for a vertex whose first close block is `j`. -/
theorem count_close {I : Finset ι} {v x : Vertex ι} {Q Cj : CertPair ι} {D : ℕ → Finset ι}
    {g j m : ℕ} (disj : ∀ j < g, ∀ j' < j, Disjoint (D j') (D j)) (hj : j < g)
    (hC : CFR (I \ blocksUpTo D j) Cj)
    (hform : ∀ i, (i ∈ blocksUpTo D j → Q.out x i = (x i != v i) ∧ Q.cert x i = true) ∧
      (i ∉ blocksUpTo D j → Q.out x i = Cj.out x i ∧ Q.cert x i = Cj.cert x i))
    (hfirst : ∀ j' < j, ¬IsClose m v (D j') x) :
    j * m + Cj.certCount x ≤ Q.certCount x := by
  classical
  let t : ℕ → Finset ι := fun j' => (D j').filter fun i => x i ≠ v i
  let T1 := (Finset.range j).biUnion t
  let T2 := Finset.univ.filter fun i => Cj.out x i = true ∧ Cj.cert x i = true
  have hT1U : T1 ⊆ blocksUpTo D j := by
    intro i hi
    obtain ⟨j', hj', hi'⟩ := Finset.mem_biUnion.1 hi
    exact Finset.mem_biUnion.2 ⟨j', Finset.mem_range.2 (by have := Finset.mem_range.1 hj'; omega),
      (Finset.mem_filter.1 hi').1⟩
  have hT2U : ∀ i ∈ T2, i ∉ blocksUpTo D j := by
    intro i hi hU
    have hc := (Finset.mem_filter.1 hi).2.2
    rw [hC.good.cert_off x i (by simp [hU])] at hc
    exact absurd hc (by simp)
  have hdisj : Disjoint T1 T2 := Finset.disjoint_left.2 fun i h1 h2 => hT2U i h2 (hT1U h1)
  have hsub : T1 ∪ T2 ⊆ Finset.univ.filter fun i => Q.out x i = true ∧ Q.cert x i = true := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨j', _, hi'⟩ := Finset.mem_biUnion.1 h
      obtain ⟨o, c⟩ := (hform i).1 (hT1U h)
      have hne := (Finset.mem_filter.1 hi').2
      exact ⟨by rw [o]; simpa using hne, c⟩
    · obtain ⟨o, c⟩ := (hform i).2 (hT2U i h)
      have := (Finset.mem_filter.1 h).2
      exact ⟨by rw [o]; exact this.1, by rw [c]; exact this.2⟩
  have h1 : j * m ≤ T1.card :=
    card_biUnion_blocks_ge disj hj.le (fun j' _ => Finset.filter_subset _ _)
      (fun j' hj' => not_lt.1 (hfirst j' hj'))
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  unfold CertPair.certCount
  change _ + T2.card ≤ _
  omega

/-- Counting for a vertex close to no block. -/
theorem count_far {v x : Vertex ι} {Q : CertPair ι} {D : ℕ → Finset ι} {g m ℓ : ℕ}
    (disj : ∀ j < g, ∀ j' < j, Disjoint (D j') (D j)) (hcard : ∀ j < g, (D j).card = ℓ)
    (hm : 1 ≤ m) (hml : m ≤ ℓ)
    (hesc : ∀ j < g, ∀ K ∈ (D j).powersetCard (ℓ - m + 1), Q.HasEscape K v x) :
    g * m ≤ Q.certCount x := by
  classical
  let t : ℕ → Finset ι := fun j =>
    (D j).filter fun i => x i ≠ v i ∧ Q.out x i = true ∧ Q.cert x i = true
  have ht : ∀ j < g, m ≤ (t j).card := by
    intro j hj
    by_contra hlt
    have hsd : (D j \ t j).card = ℓ - (t j).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard j hj]
    obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq (s := D j \ t j) (n := ℓ - m + 1)
      (by omega)
    obtain ⟨i, hi, hne, o, c⟩ := hesc j hj K
      (Finset.mem_powersetCard.2 ⟨hK.trans Finset.sdiff_subset, hKc⟩)
    have := Finset.mem_sdiff.1 (hK hi)
    exact this.2 (Finset.mem_filter.2 ⟨this.1, hne, o, c⟩)
  have h1 := card_biUnion_blocks_ge (t := t) disj le_rfl
    (fun j _ => Finset.filter_subset _ _) ht
  have hsub : (Finset.range g).biUnion t ⊆
      Finset.univ.filter fun i => Q.out x i = true ∧ Q.cert x i = true := by
    intro i hi
    obtain ⟨j, _, hi'⟩ := Finset.mem_biUnion.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi').2.2⟩
  exact h1.trans (Finset.card_le_card hsub)

end Count

namespace Tree

theorem pair_node (p : Params) (v : Vertex ι) (A : CertPair ι) (g : ℕ) (D : ℕ → Finset ι)
    (child : ℕ → Tree ι) (I : Finset ι) :
    (node v A g D child).pair p I =
      nodePair (p.blockSize - p.m + 1) v A g D
        (fun j => (child j).pair p (I \ blocksUpTo D j)) := by
  rw [Tree.pair]; rfl

theorem nodeHyp_of_valid (p : Params) {v : Vertex ι} {A : CertPair ι} {g : ℕ}
    {D : ℕ → Finset ι} {child : ℕ → Tree ι} {I : Finset ι} {h : ℕ}
    (hT : (node v A g D child).Valid p I h)
    (hch : ∀ j < g, CFR (I \ blocksUpTo D j) ((child j).pair p (I \ blocksUpTo D j))) :
    NodeHyp I v A g D (fun j => (child j).pair p (I \ blocksUpTo D j))
      (p.blockSize - p.m + 1) := by
  rw [Tree.Valid] at hT
  obtain ⟨-, -, hD, -, hA, hfaces, -⟩ := hT
  exact ⟨fun j hj => (hD j hj).1, hA, hfaces, hch⟩

/-- Observation 9 (`obs:well-defined`): all replacements of Algorithm 1 are
permitted, and the certified USO assigned to a node is in `R(I)`. -/
theorem pair_cfr (p : Params) : ∀ (T : Tree ι) (I : Finset ι) (h : ℕ),
    T.Valid p I h → CFR I (T.pair p I)
  | leaf v, I, _, _ => by rw [Tree.pair]; exact CFR.uniform I v
  | node v A g D child, I, h, hT => by
    have hch : ∀ j < g, CFR (I \ blocksUpTo D j) ((child j).pair p (I \ blocksUpTo D j)) := by
      intro j hj
      have hT' := hT
      rw [Tree.Valid] at hT'
      exact pair_cfr p (child j) _ (h + 1) (hT'.2.2.2.2.2.2 j hj)
    rw [pair_node]
    exact nodePair_cfr (nodeHyp_of_valid p hT hch)

/-- The coordinate tree has depth at most `m`, so every route has length at
most `m`. -/
theorem route_le (p : Params) : ∀ (T : Tree ι) (I : Finset ι) (h : ℕ) (x : Vertex ι),
    T.Valid p I h → h ≤ p.m → h + T.routeLength p x ≤ p.m
  | leaf v, _, h, x, _, hh => by rw [Tree.routeLength]; omega
  | node v A g D child, I, h, x, hT, hh => by
    rw [Tree.Valid] at hT
    have hne : h ≠ p.m := fun e => hT.1 (Or.inl e)
    rw [Tree.routeLength]
    split
    · omega
    · rename_i j heq
      have hj := (find_range_some heq).1
      have := route_le p (child j) _ (h + 1) x (hT.2.2.2.2.2.2 j hj) (by omega)
      omega

/-! ### Routes -/

theorem routeNode_succ (p : Params) (x : Vertex ι) (T : Tree ι) (I : Finset ι) : ∀ h : ℕ,
    T.routeNode p x I (h + 1) = (T.next p x I).bind fun u => u.1.routeNode p x u.2 h
  | 0 => by
    simp only [routeNode, Option.bind_some]
    cases T.next p x I <;> rfl
  | h + 1 => by
    rw [routeNode, routeNode_succ p x T I h, Option.bind_assoc]
    rfl

/-- The last node of the route: it has depth `routeLength`, and the route ends
there. -/
theorem routeNode_last (p : Params) (x : Vertex ι) : ∀ (T : Tree ι) (I : Finset ι),
    ∃ U J, T.routeNode p x I (T.routeLength p x) = some (U, J) ∧ U.next p x J = none
  | leaf v, I => ⟨leaf v, I, rfl, rfl⟩
  | node v A g D child, I => by
    cases heq : (List.range g).find? (fun j => decide (IsClose p.m v (D j) x)) with
    | none =>
      refine ⟨node v A g D child, I, ?_, ?_⟩
      · simp only [routeLength, heq]; rfl
      · simp only [next, heq]; rfl
    | some j =>
      obtain ⟨U, J, h1, h2⟩ := routeNode_last p x (child j) (I \ blocksUpTo D j)
      refine ⟨U, J, ?_, h2⟩
      simp only [routeLength, heq]
      rw [routeNode_succ]
      simp only [next, heq, Option.map_some, Option.bind_some]
      exact h1

variable [Fintype ι]

/-! ### Lemma 11 (`lem:node-pair`) -/

/-- Lemma 11, first statement: at a vertex close to no block of `u`, the
certified USOs `B_u` and `A'` give the same answer, and there are at least `km`
certified outgoing edges in `B_u`. -/
theorem node_far (p : Params) (hp : p.Good) {v : Vertex ι} {A : CertPair ι} {g : ℕ}
    {D : ℕ → Finset ι} {child : ℕ → Tree ι} {I : Finset ι} {h : ℕ}
    (hT : (node v A g D child).Valid p I h) {x : Vertex ι}
    (hx : ∀ j < g, ¬IsClose p.m v (D j) x) :
    ((node v A g D child).pair p I).out x = A.out x ∧
    g * p.m ≤ ((node v A g D child).pair p I).certCount x := by
  have hT' := hT
  rw [Tree.Valid] at hT'
  obtain ⟨-, -, hD, hdisj, -, -, hchV⟩ := hT'
  have hcard : ∀ j < g, (D j).card = p.blockSize := fun j hj => (hD j hj).2
  have hch : ∀ j < g, CFR (I \ blocksUpTo D j) ((child j).pair p (I \ blocksUpTo D j)) :=
    fun j hj => pair_cfr p (child j) _ (h + 1) (hchV j hj)
  have H := nodeHyp_of_valid p hT hch
  rw [pair_node]
  obtain ⟨ho, hesc⟩ := nodePair_far H hcard hp.m_pos hp.m_le_blockSize hx
  exact ⟨ho, count_far hdisj hcard hp.m_pos hp.m_le_blockSize hesc⟩

/-- Lemma 11, second statement: let block `j` be the first block of `u` to which
`x` is close. In `B_u`, all edges at `x` in the coordinates of the blocks up to
`j` point towards `v`; in the remaining coordinates the answer at `x` is that of
`B_{u_j}`; and `cert_{B_u}(x) ≥ j m + cert_{B_{u_j}}(x)` (with `j` zero-based). -/
theorem node_close (p : Params) (hp : p.Good) {v : Vertex ι} {A : CertPair ι} {g : ℕ}
    {D : ℕ → Finset ι} {child : ℕ → Tree ι} {I : Finset ι} {h : ℕ}
    (hT : (node v A g D child).Valid p I h) {x : Vertex ι} {j : ℕ} (hj : j < g)
    (hx : IsClose p.m v (D j) x) (hfirst : ∀ j' < j, ¬IsClose p.m v (D j') x) :
    (∀ i ∈ blocksUpTo D j, ((node v A g D child).pair p I).out x i = (x i != v i)) ∧
    (∀ i ∉ blocksUpTo D j, ((node v A g D child).pair p I).out x i =
      ((child j).pair p (I \ blocksUpTo D j)).out x i) ∧
    j * p.m + ((child j).pair p (I \ blocksUpTo D j)).certCount x ≤
      ((node v A g D child).pair p I).certCount x := by
  have hT' := hT
  rw [Tree.Valid] at hT'
  obtain ⟨-, -, hD, hdisj, -, -, hchV⟩ := hT'
  have hcard : ∀ j < g, (D j).card = p.blockSize := fun j hj => (hD j hj).2
  have hch : ∀ j < g, CFR (I \ blocksUpTo D j) ((child j).pair p (I \ blocksUpTo D j)) :=
    fun j hj => pair_cfr p (child j) _ (h + 1) (hchV j hj)
  have H := nodeHyp_of_valid p hT hch
  rw [pair_node]
  have hform := nodePair_close H hcard hp.m_pos hp.m_le_blockSize hj hx hfirst
  exact ⟨fun i hi => ((hform i).1 hi).1, fun i hi => ((hform i).2 hi).1,
    count_close hdisj hj (hch j hj) hform hfirst⟩

/-- Lemma 11, last two sentences, in one statement. If two outcomes make the
same random choices at the nodes of depth less than `s` on the route of `x`, and
the certified USOs assigned to the nodes of depth `s` on the route (if the route
is that long) give the same answer at `x`, then the certified USOs assigned to
the two roots give the same answer at `x`. As in the paper, the proof applies
the second statement along the route and the first statement (or the leaf rule)
at its last node. -/
theorem out_eq_of_sameChoices (p : Params) (hp : p.Good) (x : Vertex ι) :
    ∀ (s : ℕ) (T T' : Tree ι) (I : Finset ι) (h : ℕ), T.Valid p I h → T'.Valid p I h →
      SameChoices p x s T T' →
      (∀ U J U' J', T.routeNode p x I s = some (U, J) → T'.routeNode p x I s = some (U', J') →
        (U.pair p J).out x = (U'.pair p J').out x) →
      (T.pair p I).out x = (T'.pair p I).out x
  | 0, T, T', I, _, _, _, _, hU => hU T I T' I rfl rfl
  | s + 1, leaf v, leaf v', I, _, _, _, hs, _ => by
    rw [SameChoices] at hs
    subst hs
    rfl
  | s + 1, leaf v, node w B l E child', _, _, _, _, hs, _ => by simp [SameChoices] at hs
  | s + 1, node v A g D child, leaf v', _, _, _, _, hs, _ => by simp [SameChoices] at hs
  | s + 1, node v A g D child, node w B l E child', I, h, hT, hT', hs, hU => by
    rw [SameChoices] at hs
    obtain ⟨rfl, rfl, rfl, hD, hrec⟩ := hs
    have hbl : ∀ j < g, blocksUpTo D j = blocksUpTo E j := fun j hj =>
      Finset.biUnion_congr rfl fun i hi => hD i (by have := Finset.mem_range.1 hi; omega)
    have hfind : (List.range g).find? (fun j => decide (IsClose p.m v (E j) x)) =
        (List.range g).find? (fun j => decide (IsClose p.m v (D j) x)) :=
      List.find?_congr fun j hj => by rw [hD j (List.mem_range.1 hj)]
    cases heq : (List.range g).find? (fun j => decide (IsClose p.m v (D j) x)) with
    | none =>
      have hx : ∀ j < g, ¬IsClose p.m v (D j) x := fun j hj => by
        simpa using find_range_none heq j hj
      have hx' : ∀ j < g, ¬IsClose p.m v (E j) x := fun j hj => by
        rw [← hD j hj]; exact hx j hj
      rw [(node_far p hp hT hx).1, (node_far p hp hT' hx').1]
    | some j =>
      obtain ⟨hj, hc, hfirst⟩ := find_range_some heq
      have hc' : IsClose p.m v (D j) x := by simpa using hc
      have hf' : ∀ j' < j, ¬IsClose p.m v (D j') x := fun j' hj' => by
        simpa using hfirst j' hj'
      obtain ⟨a1, a2, -⟩ := node_close p hp hT hj hc' hf'
      obtain ⟨b1, b2, -⟩ := node_close p hp hT' hj (by rw [← hD j hj]; exact hc')
        (fun j' hj' => by rw [← hD j' (by omega)]; exact hf' j' hj')
      have hV := hT
      have hV' := hT'
      rw [Tree.Valid] at hV hV'
      have hcV' := hV'.2.2.2.2.2.2 j hj
      rw [← hbl j hj] at hcV' b1 b2
      have IH := out_eq_of_sameChoices p hp x s (child j) (child' j) (I \ blocksUpTo D j)
        (h + 1) (hV.2.2.2.2.2.2 j hj) hcV' (hrec j heq) (fun U J U' J' hu hu' => by
          refine hU U J U' J' ?_ ?_
          · rw [routeNode_succ]
            simp only [next, heq, Option.map_some, Option.bind_some]
            exact hu
          · rw [routeNode_succ]
            simp only [next, hfind, heq, Option.map_some, Option.bind_some]
            rw [← hbl j hj]
            exact hu')
      funext i
      by_cases hi : i ∈ blocksUpTo D j
      · rw [a1 i hi, b1 i hi]
      · rw [a2 i hi, b2 i hi, IH]

/-- Lemma 11, last sentence: for a node `u` of depth `s` on the route of `x`,
the answer at `x` in `B_r` depends on the certified USO assigned to `u` only
through its answer at `x`, given the random choices at the earlier nodes of the
route. -/
theorem route_answer_node (p : Params) (hp : p.Good) (x : Vertex ι) (s : ℕ) (T T' : Tree ι)
    (I : Finset ι) (hT : T.Valid p I 0) (hT' : T'.Valid p I 0) (hs : SameChoices p x s T T')
    {U U' : Tree ι} {J J' : Finset ι} (hu : T.routeNode p x I s = some (U, J))
    (hu' : T'.routeNode p x I s = some (U', J'))
    (hout : (U.pair p J).out x = (U'.pair p J').out x) :
    (T.pair p I).out x = (T'.pair p I).out x :=
  out_eq_of_sameChoices p hp x s T T' I 0 hT hT' hs fun U₁ J₁ U₂ J₂ h1 h2 => by
    rw [hu] at h1
    rw [hu'] at h2
    cases h1
    cases h2
    exact hout

/-- Lemma 11, second to last sentence: the answer at `x` in `B_r` depends only
on the random choices at the nodes of the route of `x`. -/
theorem route_answer (p : Params) (hp : p.Good) (x : Vertex ι) (T T' : Tree ι)
    (I : Finset ι) (hT : T.Valid p I 0) (hT' : T'.Valid p I 0)
    (hs : SameChoices p x (T.routeLength p x + 1) T T') :
    (T.pair p I).out x = (T'.pair p I).out x :=
  out_eq_of_sameChoices p hp x _ T T' I 0 hT hT' hs fun U J U' J' h1 _ => by
    obtain ⟨V, K, hl, hn⟩ := routeNode_last p x T I
    rw [routeNode, hl] at h1
    simp only [Option.bind_some, hn] at h1
    cases h1

/-! ### Lemma 12 (`lem:route-tree`) -/

/-- One edge of a route (the induction step in the proof of Lemma 12): if the
route continues from `u'` to its child `u`, then
`cert_{B_{u'}}(x) ≥ a(|I'| - |I|)/8 - m + cert_{B_u}(x)`. -/
theorem next_cert (p : Params) (hp : p.Good) {T U : Tree ι} {I J : Finset ι} {h : ℕ}
    {x : Vertex ι} (hT : T.Valid p I h) (hnx : T.next p x I = some (U, J)) :
    U.Valid p J (h + 1) ∧
    p.a * ((I.card : ℝ) - J.card) / 8 - p.m + ((U.pair p J).certCount x : ℝ) ≤
      ((T.pair p I).certCount x : ℝ) := by
  cases T with
  | leaf v => simp [next] at hnx
  | node v A g D child =>
    have hT' := hT
    rw [Tree.Valid] at hT'
    obtain ⟨-, -, hD, hdisj, -, -, hchV⟩ := hT'
    have hcard : ∀ j < g, (D j).card = p.blockSize := fun j hj => (hD j hj).2
    cases heq : (List.range g).find? (fun j => decide (IsClose p.m v (D j) x)) with
    | none => simp [next, heq] at hnx
    | some j =>
      simp only [next, heq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnx
      obtain ⟨rfl, rfl⟩ := hnx
      obtain ⟨hj, hclose, hfirst⟩ := find_range_some heq
      have hclose' : IsClose p.m v (D j) x := by simpa using hclose
      have hfirst' : ∀ j' < j, ¬IsClose p.m v (D j') x := by
        intro j' hj'
        have := hfirst j' hj'
        simpa using this
      refine ⟨hchV j hj, ?_⟩
      have hcount := (node_close p hp hT hj hclose' hfirst').2.2
      have hcount' : (j : ℝ) * p.m +
          (((child j).pair p (I \ blocksUpTo D j)).certCount x : ℝ) ≤
          (((node v A g D child).pair p I).certCount x : ℝ) := by
        exact_mod_cast hcount
      have hsub : blocksUpTo D j ⊆ I := by
        unfold blocksUpTo
        exact Finset.biUnion_subset.2 fun j' hj' =>
          (hD j' (by have := Finset.mem_range.1 hj'; omega)).1
      have hUcard := card_blocksUpTo hdisj hj hcard
      have hsd : ((I \ blocksUpTo D j).card : ℝ) = I.card - ((j : ℝ) + 1) * p.blockSize := by
        rw [Finset.card_sdiff_of_subset hsub, hUcard]
        have : (j + 1) * p.blockSize ≤ I.card := by
          rw [← hUcard]; exact Finset.card_le_card hsub
        push_cast [Nat.cast_sub this]
        ring
      have hslope := hp.slope
      rw [hsd]
      have e : p.a * ((I.card : ℝ) - (I.card - ((j : ℝ) + 1) * p.blockSize)) / 8 =
          ((j : ℝ) + 1) * (p.a * p.blockSize / 8) := by ring
      rw [e, hslope]
      linarith

/-- Lemma 12 (`lem:route-tree`), the inequality: for a node `u` of depth `h` on
the route of `x`, with coordinate set `I`,
`cert_{B_r}(x) ≥ a(d - |I|)/8 - hm + cert_{B_u}(x)`. The proof is the paper's
induction on `h`; it also records that `u` is a valid outcome at depth `h`. -/
theorem route_tree (p : Params) (hp : p.Good) (T : Tree ι) (I₀ : Finset ι)
    (hT : T.Valid p I₀ 0) (x : Vertex ι) : ∀ (h : ℕ) (U : Tree ι) (I : Finset ι),
    T.routeNode p x I₀ h = some (U, I) →
    U.Valid p I h ∧
    p.a * ((I₀.card : ℝ) - I.card) / 8 - h * p.m + ((U.pair p I).certCount x : ℝ) ≤
      ((T.pair p I₀).certCount x : ℝ)
  | 0, U, I, hu => by
    simp only [routeNode, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact ⟨hT, by simp⟩
  | h + 1, U, I, hu => by
    rw [routeNode] at hu
    cases hprev : T.routeNode p x I₀ h with
    | none => simp [hprev] at hu
    | some u' =>
      obtain ⟨U', I'⟩ := u'
      rw [hprev, Option.bind_some] at hu
      obtain ⟨hV', hih⟩ := route_tree p hp T I₀ hT x h U' I' hprev
      obtain ⟨hV, hstep⟩ := next_cert p hp hV' hu
      refine ⟨hV, ?_⟩
      push_cast
      linarith

/-- Lemma 12 (`lem:route-tree`), last statement: a vertex whose route has length
less than `m` has more than `ad/8 - 2√n` certified outgoing edges in `B_r`. -/
theorem route_short (p : Params) (hp : p.Good) (T : Tree ι) (I₀ : Finset ι)
    (hT : T.Valid p I₀ 0) (x : Vertex ι) (hx : T.routeLength p x < p.m) :
    p.a * (I₀.card : ℝ) / 8 - 2 * Real.sqrt p.n < ((T.pair p I₀).certCount x : ℝ) := by
  obtain ⟨U, I, hlast, hend⟩ := routeNode_last p x T I₀
  obtain ⟨hV, hineq⟩ := route_tree p hp T I₀ hT x _ U I hlast
  have ha := hp.ha
  have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast hp.m_pos
  have hmsq := hp.m_sq_le
  have hmle := hp.m_le_sqrt
  -- the last node `u` of the route: `cert_{B_u}(x) > a|I|/8 - √n`
  have hclaim : p.a * (I.card : ℝ) / 8 - Real.sqrt p.n < ((U.pair p I).certCount x : ℝ) := by
    have hc0 : (0 : ℝ) ≤ ((U.pair p I).certCount x : ℝ) := Nat.cast_nonneg _
    cases U with
    | leaf v =>
      rw [Tree.Valid] at hV
      rcases hV with e | hlt
      · omega
      · rw [lt_div_iff₀ ha] at hlt
        linarith
    | node v A g D child =>
      have hfar : ∀ j < g, ¬IsClose p.m v (D j) x := by
        intro j hj
        cases heq : (List.range g).find? (fun j => decide (IsClose p.m v (D j) x)) with
        | none => simpa using find_range_none heq j hj
        | some j' => simp [next, heq] at hend
      have hcount := (node_far p hp hV hfar).2
      have hcount' : (g : ℝ) * p.m ≤ (((node v A g D child).pair p I).certCount x : ℝ) := by
        exact_mod_cast hcount
      have hV' := hV
      rw [Tree.Valid] at hV'
      have hg : g = I.card / p.blockSize := hV'.2.1.trans (hp.numChildren_eq I)
      have hIlt : I.card < p.blockSize * (g + 1) := by
        rw [hg]; exact Nat.lt_mul_div_succ _ hp.blockSize_pos
      have hIlt' : (I.card : ℝ) < p.blockSize * ((g : ℝ) + 1) := by exact_mod_cast hIlt
      have e1 : p.a * (I.card : ℝ) / 8 < (p.a * p.blockSize / 8) * ((g : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hIlt' ha
        nlinarith
      rw [hp.slope] at e1
      nlinarith
  have hh : ((T.routeLength p x : ℕ) : ℝ) + 1 ≤ p.m := by exact_mod_cast hx
  have hhm : ((T.routeLength p x : ℕ) : ℝ) * p.m ≤ Real.sqrt p.n := by
    nlinarith
  have e : p.a * ((I₀.card : ℝ) - I.card) / 8 =
      p.a * (I₀.card : ℝ) / 8 - p.a * (I.card : ℝ) / 8 := by ring
  rw [e] at hineq
  linarith

end Tree

end USOsuperpolynomial
