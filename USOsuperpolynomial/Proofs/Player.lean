module

public import USOsuperpolynomial.Defs.Query

/-! Query players that may stop, their traces, and the simulation argument used
in the proof of Lemma 6: the queries of a player that fall into one child of a
node are the trace of a derived player interacting with that child alone. -/

@[expose] public section

namespace USOsuperpolynomial

open Finset

variable {ι : Type*}

/-- A player: next query from the answers so far, or stop. -/
abbrev Player (ι : Type*) := List (Answer ι) → Option (Vertex ι)

/-- The queries made by `pl` against the oracle `f` in at most `N` further
steps, starting from the answer history `hist`. -/
def go (pl : Player ι) (f : Vertex ι → Answer ι) : ℕ → List (Answer ι) → List (Vertex ι)
  | 0, _ => []
  | N + 1, hist => (pl hist).elim [] (fun x => x :: go pl f N (hist ++ [f x]))

theorem go_none {pl : Player ι} {f : Vertex ι → Answer ι} {N : ℕ} {hist : List (Answer ι)}
    (h : pl hist = none) : go pl f (N + 1) hist = [] := by
  simp [go, h]

theorem go_some {pl : Player ι} {f : Vertex ι → Answer ι} {N : ℕ} {hist : List (Answer ι)}
    {x : Vertex ι} (h : pl hist = some x) :
    go pl f (N + 1) hist = x :: go pl f N (hist ++ [f x]) := by
  simp [go, h]

theorem go_shift (P : Player ι) (f : Vertex ι → Answer ι) (pre : List (Answer ι)) :
    ∀ (k : ℕ) (L : List (Answer ι)),
      go P f k (pre ++ L) = go (fun L => P (pre ++ L)) f k L
  | 0, _ => rfl
  | k + 1, L => by
    cases h : P (pre ++ L) with
    | none => rw [go_none h, go_none (pl := fun L => P (pre ++ L)) h]
    | some x =>
      rw [go_some h, go_some (pl := fun L => P (pre ++ L)) h, List.append_assoc,
        go_shift P f pre k]

/-- The derived player: simulate `pl`, answering queries with `R x = false` by
`f₀` and passing the queries with `R x = true` on to the real oracle, whose
answer `b` is turned into the answer `h b x` for `pl`. -/
def sim (pl : Player ι) (R : Vertex ι → Bool) (h : Answer ι → Vertex ι → Answer ι)
    (f₀ : Vertex ι → Answer ι) : ℕ → List (Answer ι) → Player ι
  | 0, _, _ => none
  | n + 1, hist, rem =>
    (pl hist).elim none fun x =>
      if R x = true then
        match rem with
        | [] => some x
        | b :: rem' => sim pl R h f₀ n (hist ++ [h b x]) rem'
      else sim pl R h f₀ n (hist ++ [f₀ x]) rem

theorem sim_trace (pl : Player ι) (R : Vertex ι → Bool) (h : Answer ι → Vertex ι → Answer ι)
    (f₀ f c : Vertex ι → Answer ι)
    (hf : ∀ x, f x = if R x = true then h (c x) x else f₀ x) :
    ∀ (n : ℕ) (hist : List (Answer ι)) (n' : ℕ), n ≤ n' →
      go (sim pl R h f₀ n hist) c n' [] = (go pl f n hist).filter R
  | 0, hist, n', _ => by
    cases n' with
    | zero => rfl
    | succ k => rw [go_none (by rfl)]; rfl
  | n + 1, hist, n', hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    cases hp : pl hist with
    | none =>
      rw [go_none hp, go_none (by simp [sim, hp])]; rfl
    | some x =>
      rw [go_some hp]
      by_cases hR : R x = true
      · have h0 : sim pl R h f₀ (n + 1) hist [] = some x := by simp [sim, hp, hR]
        have hfun : (fun L => sim pl R h f₀ (n + 1) hist ([c x] ++ L)) =
            sim pl R h f₀ n (hist ++ [h (c x) x]) := by
          funext L; simp [sim, hp, hR]
        rw [go_some h0, List.filter_cons_of_pos hR, List.nil_append]
        have := go_shift (sim pl R h f₀ (n + 1) hist) c [c x] k []
        rw [List.append_nil] at this
        rw [this, hfun, sim_trace pl R h f₀ f c hf n _ k (by omega), hf x, if_pos hR]
      · have hfun : sim pl R h f₀ (n + 1) hist = sim pl R h f₀ n (hist ++ [f₀ x]) := by
          funext L; simp [sim, hp, hR]
        rw [List.filter_cons_of_neg hR, hfun,
          sim_trace pl R h f₀ f c hf n _ (k + 1) (by omega), hf x, if_neg hR]

/-- The strategy that follows a player and queries a dummy vertex once the
player has stopped. -/
def Player.toStrategy (pl : Player ι) : Strategy ι := fun L => (pl L).getD (fun _ => false)

/-- If the first `q` queries of the player against `f'` lie in a region where
`f` and `f'` agree, then the first `q` queries against `f` lie in this region. -/
theorem go_prefix (pl : Player ι) (G : Vertex ι → Prop) (f f' : Vertex ι → Answer ι)
    (hG : ∀ x, G x → f x = f' x) (q : ℕ) (hq : ∀ k < q, G (query pl.toStrategy f' k)) :
    ∀ (N k i : ℕ) (x : Vertex ι), k + i < q →
      (go pl f N (answers pl.toStrategy f' k))[i]? = some x → G x
  | 0, k, i, x, _, h => by simp [go] at h
  | N + 1, k, i, x, hki, h => by
    cases hp : pl (answers pl.toStrategy f' k) with
    | none => rw [go_none hp] at h; simp at h
    | some y =>
      have hy : query pl.toStrategy f' k = y := by
        simp [query, Player.toStrategy, hp]
      have hGy : G y := hy ▸ hq k (by omega)
      rw [go_some hp] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact h ▸ hGy
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        have hans : answers pl.toStrategy f' k ++ [f y] = answers pl.toStrategy f' (k + 1) := by
          rw [answers, hG y hGy]
          congr 2
          rw [← hy]; rfl
        rw [hans] at h
        exact go_prefix pl G f f' hG q hq N (k + 1) i x (by omega) h

/-- The trace of a strategy that never stops. -/
theorem go_strategy (S : Strategy ι) (f : Vertex ι → Answer ι) :
    ∀ (N k : ℕ), go (fun L => some (S L)) f N (answers S f k) =
      (List.range N).map (fun i => query S f (k + i))
  | 0, _ => rfl
  | N + 1, k => by
    rw [go_some (x := S (answers S f k)) rfl, List.range_succ_eq_map, List.map_cons, List.map_map]
    have : answers S f k ++ [f (S (answers S f k))] = answers S f (k + 1) := rfl
    rw [this, go_strategy S f N (k + 1)]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    congr 1
    omega

theorem filter_prefix {α : Type*} (p : α → Bool) (L : List α) (q : ℕ)
    (h : ∀ i < q, ∀ x, L[i]? = some x → p x = false) :
    (L.filter p).length ≤ L.length - q := by
  have h1 : (L.take q).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [List.getElem?_take] at hi
    split_ifs at hi with hlt
    · simp [h i hlt a hi]
  calc (L.filter p).length = ((L.take q ++ L.drop q).filter p).length := by
        rw [List.take_append_drop]
    _ = ((L.drop q).filter p).length := by rw [List.filter_append, h1, List.nil_append]
    _ ≤ (L.drop q).length := List.length_filter_le _ _
    _ = L.length - q := by simp

/-- Each query is routed to at most one child. -/
theorem sum_routes {α : Type*} (route : α → Option ℕ) (g : ℕ) (L : List α) :
    ∑ j ∈ range g, (L.filter fun x => route x == some j).length ≤
      (L.filter fun x => (route x).isSome).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : ∑ j ∈ range g, (if (route x == some j) = true then 1 else 0) ≤
        if (route x).isSome = true then 1 else 0 := by
      cases hr : route x with
      | none => simp
      | some j0 =>
        simp only [beq_iff_eq, Option.some.injEq, Option.isSome_some, if_true]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
    have e1 : ∀ j, ((x :: L).filter fun x => route x == some j).length =
        (L.filter fun x => route x == some j).length +
          (if (route x == some j) = true then 1 else 0) := by
      intro j
      by_cases h : (route x == some j) = true
      · simp [List.filter_cons, h]
      · simp [List.filter_cons, h]
    have e2 : ((x :: L).filter fun x => (route x).isSome).length =
        (L.filter fun x => (route x).isSome).length +
          (if (route x).isSome = true then 1 else 0) := by
      by_cases h : (route x).isSome = true
      · simp [List.filter_cons, h]
      · simp [List.filter_cons, h]
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_add_distrib, e2]
    omega

theorem sum_div_le (t : ℕ → ℕ) (q : ℕ) (hq : 0 < q) :
    ∀ g, ∑ j ∈ range g, t j / q ≤ (∑ j ∈ range g, t j) / q
  | 0 => by simp
  | g + 1 => by
    rw [sum_range_succ, sum_range_succ]
    have ih := sum_div_le t q hq g
    rw [Nat.le_div_iff_mul_le hq, add_mul]
    have h1 := (Nat.le_div_iff_mul_le hq).1 ih
    have h2 := Nat.div_mul_le_self (t g) q
    linarith

/-- The arithmetic of the potential in the proof of Lemma 6. -/
theorem potential_le (t : ℕ → ℕ) (g n q c T : ℕ) (hq : 1 ≤ q) (hg : g ≤ n)
    (hs : ∑ j ∈ range g, t j ≤ T - q) :
    ∑ j ∈ range g, (if t j = 0 then 0 else 1 + n * (t j / q)) ≤ n * (T / q) ∧
    ∑ j ∈ range g, (t j - c) ≤ T - (c + q) := by
  constructor
  · by_cases h0 : ∑ j ∈ range g, t j = 0
    · have h00 : ∀ j ∈ range g, t j = 0 := by simpa using h0
      rw [sum_eq_zero (fun j hj => by simp only [h00 j hj, if_true])]
      exact Nat.zero_le _
    · have hT : (∑ j ∈ range g, t j) + q ≤ T := by omega
      have h1 : (∑ j ∈ range g, t j) / q + 1 ≤ T / q := by
        rw [← Nat.add_div_right _ hq]; exact Nat.div_le_div_right hT
      calc ∑ j ∈ range g, (if t j = 0 then 0 else 1 + n * (t j / q))
          ≤ ∑ j ∈ range g, (1 + n * (t j / q)) :=
            sum_le_sum fun j _ => by split_ifs <;> simp
        _ = g + n * ∑ j ∈ range g, t j / q := by rw [sum_add_distrib, mul_sum]; simp
        _ ≤ n + n * ((∑ j ∈ range g, t j) / q) :=
            add_le_add hg (Nat.mul_le_mul_left n (sum_div_le t q hq g))
        _ = n * ((∑ j ∈ range g, t j) / q + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left n h1
  · have hsub : ∀ g, ∑ j ∈ range g, (t j - c) ≤ (∑ j ∈ range g, t j) - c := by
      intro g
      induction g with
      | zero => simp
      | succ g ih => rw [sum_range_succ, sum_range_succ]; omega
    have := hsub g
    omega

end USOsuperpolynomial
