module

public import USOsuperpolynomial.Proofs.Extend
public import USOsuperpolynomial.Proofs.PlaceFaces
public import USOsuperpolynomial.Defs.Construction

/-! One non-leaf node of the construction: the replacement loop of lines 7–11
of Algorithm 1.

`Inv` is the loop invariant. It records, for every vertex, either that it lies
in no face replaced so far (then its answer is that of `A'` and its
certified edges toward `v` are intact), or the smallest block index `j` of a
replaced face containing it (then its edges in `D_0 ∪ ⋯ ∪ D_j` are certified and
point toward `v`, and the other edges are those of child `j`). -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

open CertPair

theorem blocksUpTo_mono (D : ℕ → Finset ι) {j j' : ℕ} (h : j ≤ j') :
    blocksUpTo D j ⊆ blocksUpTo D j' := by
  unfold blocksUpTo
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 (by omega))

theorem subset_blocksUpTo (D : ℕ → Finset ι) (j : ℕ) : D j ⊆ blocksUpTo D j := by
  unfold blocksUpTo
  exact Finset.subset_biUnion_of_mem D (Finset.mem_range.2 (Nat.lt_succ_self j))

theorem CertPair.replace_cert_out_notMem {P B : CertPair ι} {E : Finset ι} {u x : Vertex ι}
    {i : ι} (hx : ¬InFace E u x) (hi : i ∉ E) : (P.replace E u B).cert x i = P.cert x i := by
  have hf : ¬InFace E u (flip x i) := fun h => hx ((inFace_flip_of_notMem hi).1 h)
  rw [replace_cert_out_out hx hf]; simp [hi]

theorem CertPair.head_of_toward {P : CertPair ι} {v x : Vertex ι} {i : ι}
    (h : P.out x i = (x i != v i)) : P.head x i = v i := by
  simp only [head, h]
  cases hx : x i <;> cases hv : v i <;> simp

/-- One replacement of line 11. -/
def nodeStep (v : Vertex ι) (D : ℕ → Finset ι) (C : ℕ → CertPair ι) (j : ℕ)
    (acc : CertPair ι) (K : Finset ι) : CertPair ι :=
  acc.replace K v ((C j).extend (blocksUpTo D j \ K) v)

/-- The certified USO after the loop of lines 7–11, with `C j` that of child `j`. -/
noncomputable def nodePair (fs : ℕ) (v : Vertex ι) (A : CertPair ι) (g : ℕ)
    (D : ℕ → Finset ι) (C : ℕ → CertPair ι) : CertPair ι :=
  (List.range g).foldr
    (fun j acc => ((D j).powersetCard fs).toList.foldl (nodeStep v D C j) acc) A

/-- What the loop needs from the node. -/
structure NodeHyp (I : Finset ι) (v : Vertex ι) (A : CertPair ι) (g : ℕ)
    (D : ℕ → Finset ι) (C : ℕ → CertPair ι) (fs : ℕ) : Prop where
  sub : ∀ j < g, D j ⊆ I
  hA : CFR I A
  faces : ∀ j < g, ∀ K ∈ (D j).powersetCard fs,
    A.CertifiedFace K v ∧ ∀ x, ¬InFace K v x → A.HasEscape K v x
  hC : ∀ j < g, CFR (I \ blocksUpTo D j) (C j)

/-- The loop invariant; `Done j K` says that `F(K, v)` with `K ⊆ D_j` has been replaced. -/
structure Inv (I : Finset ι) (v : Vertex ι) (A : CertPair ι) (D : ℕ → Finset ι)
    (C : ℕ → CertPair ι) (Done : ℕ → Finset ι → Prop) (Q : CertPair ι) : Prop where
  cfr : CFR I Q
  unc : ∀ x, (∀ j K, Done j K → ¬InFace K v x) →
    Q.out x = A.out x ∧ ∀ i, A.cert x i = true → A.head x i = v i → Q.cert x i = true
  cov : ∀ x j K, Done j K → InFace K v x →
    (∀ j' K', Done j' K' → InFace K' v x → j ≤ j') →
    ∀ i, (i ∈ blocksUpTo D j → Q.out x i = (x i != v i) ∧ Q.cert x i = true) ∧
      (i ∉ blocksUpTo D j → Q.out x i = (C j).out x i ∧ Q.cert x i = (C j).cert x i)

variable {I : Finset ι} {v : Vertex ι} {A : CertPair ι} {g : ℕ} {D : ℕ → Finset ι}
  {C : ℕ → CertPair ι} {fs : ℕ}

theorem Inv.congr {Done Done' : ℕ → Finset ι → Prop} {Q : CertPair ι}
    (h : ∀ j K, Done j K ↔ Done' j K) (hQ : Inv I v A D C Done Q) : Inv I v A D C Done' Q := by
  have : Done = Done' := funext fun j => funext fun K => propext (h j K)
  subst this; exact hQ

theorem NodeHyp.upTo_subset (H : NodeHyp I v A g D C fs) {j : ℕ} (hj : j < g) :
    blocksUpTo D j ⊆ I := by
  unfold blocksUpTo
  intro i hi
  obtain ⟨j', hj', hi'⟩ := Finset.mem_biUnion.1 hi
  exact H.sub j' (by have := Finset.mem_range.1 hj'; omega) hi'

theorem Inv.step (H : NodeHyp I v A g D C fs) {Done : ℕ → Finset ι → Prop} {Q : CertPair ι}
    (hQ : Inv I v A D C Done Q) {j : ℕ} {K : Finset ι} (hj : j < g)
    (hK : K ∈ (D j).powersetCard fs) (hmin : ∀ j' K', Done j' K' → j ≤ j') :
    Inv I v A D C (fun j' K' => Done j' K' ∨ (j' = j ∧ K' = K)) (nodeStep v D C j Q K) := by
  classical
  have hKD : K ⊆ D j := (Finset.mem_powersetCard.1 hK).1
  have hKU : K ⊆ blocksUpTo D j := hKD.trans (subset_blocksUpTo D j)
  have hUI : blocksUpTo D j ⊆ I := H.upTo_subset hj
  have hcertA := (H.faces j hj K hK).1
  have pre : Q.CertifiedFace K v := by
    intro x hx i hi
    by_cases hcov : ∃ j', ∃ K', Done j' K' ∧ InFace K' v x
    · obtain ⟨K', hd, hx'⟩ := Nat.find_spec hcov
      have hminx : ∀ j'' K'', Done j'' K'' → InFace K'' v x → Nat.find hcov ≤ j'' :=
        fun j'' K'' h1 h2 => Nat.find_min' hcov ⟨K'', h1, h2⟩
      have := (hQ.cov x _ K' hd hx' hminx i).1 (blocksUpTo_mono D (hmin _ _ hd) (hKU hi))
      exact ⟨this.2, by rw [this.1, hx i hi]; simp⟩
    · have hunc : ∀ j' K', Done j' K' → ¬InFace K' v x :=
        fun j' K' hd hx' => hcov ⟨j', K', hd, hx'⟩
      obtain ⟨ho, hc⟩ := hQ.unc x hunc
      obtain ⟨cA, oA⟩ := hcertA x hx i hi
      exact ⟨hc i cA (head_eq_of_not_out (hx i hi) oA), by rw [ho]; exact oA⟩
  have hN : CFR (I \ K) ((C j).extend (blocksUpTo D j \ K) v) := by
    have hdisj : Disjoint (blocksUpTo D j \ K) (I \ blocksUpTo D j) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_sdiff.1 hi).1
    have := (H.hC j hj).extend (blocksUpTo D j \ K) hdisj v
    have hset : (I \ blocksUpTo D j) ∪ (blocksUpTo D j \ K) = I \ K := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => h2 (hKU h)⟩
        · exact ⟨hUI h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases h : i ∈ blocksUpTo D j
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h1, h⟩
    rwa [hset] at this
  unfold nodeStep
  refine ⟨CFR.replace v (hKU.trans hUI) hQ.cfr pre hN, ?_, ?_⟩
  · intro x hx
    have hxK : ¬InFace K v x := hx j K (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨ho, hc⟩ := hQ.unc x (fun j' K' hd => hx j' K' (Or.inl hd))
    refine ⟨?_, fun i cA hA => replace_cert_out_keep hxK (hc i cA hA) (fun _ => ?_)⟩
    · funext i; rw [replace_out_out hxK]; exact congrFun ho i
    · rw [head_congr (congrFun ho i)]; exact hA
  · intro x j1 K1 hd1 hx1 hmin1 i
    by_cases hxK : InFace K v x
    · have hj1 : j1 = j :=
        le_antisymm (hmin1 j K (Or.inr ⟨rfl, rfl⟩) hxK)
          (hd1.elim (hmin _ _) (fun h => h.1 ▸ le_rfl))
      subst hj1
      by_cases hiK : i ∈ K
      · obtain ⟨c, o⟩ := pre x hxK i hiK
        rw [replace_out_in_mem hxK hiK, replace_cert_in_mem hxK hiK]
        exact ⟨fun _ => ⟨by rw [o, hxK i hiK]; simp, c⟩, fun h => absurd (hKU hiK) h⟩
      · rw [replace_out_in hxK hiK, replace_cert_in hxK hiK]
        constructor
        · intro hiU; simp [CertPair.extend, hiU, hiK]
        · intro hiU; simp [CertPair.extend, hiU]
    · have hd : Done j1 K1 := hd1.elim id (fun h => absurd (h.2 ▸ hx1) hxK)
      have hc := hQ.cov x j1 K1 hd hx1 (fun j' K' h1 h2 => hmin1 j' K' (Or.inl h1) h2) i
      rw [replace_out_out hxK]
      constructor
      · intro hiU
        obtain ⟨o, c⟩ := hc.1 hiU
        exact ⟨o, replace_cert_out_keep hxK c (fun _ => head_of_toward o)⟩
      · intro hiU
        have hiK : i ∉ K := fun h => hiU (blocksUpTo_mono D (hmin _ _ hd) (hKU h))
        rw [replace_cert_out_notMem hxK hiK]; exact hc.2 hiU

theorem Inv.foldl (H : NodeHyp I v A g D C fs) {j : ℕ} (hj : j < g) :
    ∀ (L : List (Finset ι)) {Done : ℕ → Finset ι → Prop} {Q : CertPair ι},
      Inv I v A D C Done Q → (∀ K ∈ L, K ∈ (D j).powersetCard fs) →
      (∀ j' K', Done j' K' → j ≤ j') →
      Inv I v A D C (fun j' K' => Done j' K' ∨ (j' = j ∧ K' ∈ L))
        (L.foldl (nodeStep v D C j) Q)
  | [], Done, Q, hQ, _, _ => by
    simpa using hQ.congr (Done' := fun j' K' => Done j' K' ∨ (j' = j ∧ K' ∈ ([] : List _)))
      (by simp)
  | K :: L, Done, Q, hQ, hL, hmin => by
    have h1 := hQ.step H hj (hL K (by simp)) hmin
    have h2 := Inv.foldl H hj L h1 (fun K' hK' => hL K' (by simp [hK']))
      (fun j' K' h => h.elim (hmin j' K') (fun h => h.1 ▸ le_rfl))
    rw [List.foldl_cons]
    refine h2.congr fun j' K' => ?_
    simp only [List.mem_cons]
    tauto

theorem Inv.foldr (H : NodeHyp I v A g D C fs) :
    ∀ js : List ℕ, js.Pairwise (· < ·) → (∀ j ∈ js, j < g) →
      Inv I v A D C (fun j K => j ∈ js ∧ K ∈ (D j).powersetCard fs)
        (js.foldr (fun j acc => ((D j).powersetCard fs).toList.foldl (nodeStep v D C j) acc) A)
  | [], _, _ => by
    refine ⟨H.hA, fun x _ => ⟨rfl, fun i c _ => c⟩, fun x j K hd => ?_⟩
    simp at hd
  | j :: js, hp, hlt => by
    obtain ⟨hjs, hp'⟩ := List.pairwise_cons.1 hp
    have ih := Inv.foldr H js hp' (fun j' hj' => hlt j' (by simp [hj']))
    have := Inv.foldl H (hlt j (by simp)) ((D j).powersetCard fs).toList ih
      (fun K hK => Finset.mem_toList.1 hK) (fun j' K' h => (hjs j' h.1).le)
    rw [List.foldr_cons]
    refine this.congr fun j' K' => ?_
    simp only [List.mem_cons, Finset.mem_toList]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨Or.inr h1, h2⟩
      · exact ⟨Or.inl rfl, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact Or.inr ⟨rfl, h2⟩
      · exact Or.inl ⟨h1, h2⟩

theorem nodePair_inv (H : NodeHyp I v A g D C fs) :
    Inv I v A D C (fun j K => j < g ∧ K ∈ (D j).powersetCard fs) (nodePair fs v A g D C) := by
  have := Inv.foldr H (List.range g) List.pairwise_lt_range (fun j hj => List.mem_range.1 hj)
  exact this.congr fun j K => by simp [List.mem_range]

theorem nodePair_cfr (H : NodeHyp I v A g D C fs) : CFR I (nodePair fs v A g D C) :=
  (nodePair_inv H).cfr

/-- Closeness to a block means lying in one of its placed faces. -/
theorem close_iff {m ℓ : ℕ} {x : Vertex ι} {Dj : Finset ι} (hcard : Dj.card = ℓ)
    (hm : 1 ≤ m) (hml : m ≤ ℓ) :
    IsClose m v Dj x ↔ ∃ K ∈ Dj.powersetCard (ℓ - m + 1), InFace K v x := by
  have hsplit : (Dj.filter fun i => x i ≠ v i).card + (Dj.filter fun i => x i = v i).card = ℓ := by
    rw [← hcard]
    have := Finset.card_filter_add_card_filter_not (s := Dj) (fun i => x i ≠ v i)
    simpa using this
  constructor
  · intro h
    unfold IsClose at h
    obtain ⟨K, hK, hc⟩ := Finset.exists_subset_card_eq
      (s := Dj.filter fun i => x i = v i) (n := ℓ - m + 1) (by omega)
    exact ⟨K, Finset.mem_powersetCard.2 ⟨hK.trans (Finset.filter_subset _ _), hc⟩,
      fun i hi => (Finset.mem_filter.1 (hK hi)).2⟩
  · rintro ⟨K, hK, hx⟩
    obtain ⟨hKD, hKc⟩ := Finset.mem_powersetCard.1 hK
    have hsub : K ⊆ Dj.filter fun i => x i = v i :=
      fun i hi => Finset.mem_filter.2 ⟨hKD hi, hx i hi⟩
    have := Finset.card_le_card hsub
    unfold IsClose
    omega

section Derived

variable {m ℓ : ℕ} (H : NodeHyp I v A g D C (ℓ - m + 1))
  (hcard : ∀ j < g, (D j).card = ℓ) (hm : 1 ≤ m) (hml : m ≤ ℓ)

include H hcard hm hml

/-- A vertex whose first close block is `j`: toward `v` on `D_0 ∪ ⋯ ∪ D_j`, child `j` elsewhere. -/
theorem nodePair_close {x : Vertex ι} {j : ℕ} (hj : j < g) (hx : IsClose m v (D j) x)
    (hfirst : ∀ j' < j, ¬IsClose m v (D j') x) (i : ι) :
    (i ∈ blocksUpTo D j →
      (nodePair (ℓ - m + 1) v A g D C).out x i = (x i != v i) ∧
      (nodePair (ℓ - m + 1) v A g D C).cert x i = true) ∧
    (i ∉ blocksUpTo D j →
      (nodePair (ℓ - m + 1) v A g D C).out x i = (C j).out x i ∧
      (nodePair (ℓ - m + 1) v A g D C).cert x i = (C j).cert x i) := by
  obtain ⟨K, hK, hxK⟩ := (close_iff (hcard j hj) hm hml).1 hx
  refine (nodePair_inv H).cov x j K ⟨hj, hK⟩ hxK (fun j' K' hd hx' => ?_) i
  by_contra hlt
  exact hfirst j' (not_le.1 hlt) ((close_iff (hcard j' hd.1) hm hml).2 ⟨K', hd.2, hx'⟩)

/-- A vertex close to no block keeps the answer of `A'` and a certified escape
edge for every placed face. -/
theorem nodePair_far {x : Vertex ι} (hx : ∀ j < g, ¬IsClose m v (D j) x) :
    (nodePair (ℓ - m + 1) v A g D C).out x = A.out x ∧
    ∀ j < g, ∀ K ∈ (D j).powersetCard (ℓ - m + 1),
      (nodePair (ℓ - m + 1) v A g D C).HasEscape K v x := by
  have hunc : ∀ j K, (j < g ∧ K ∈ (D j).powersetCard (ℓ - m + 1)) → ¬InFace K v x :=
    fun j K hd hxK => hx j hd.1 ((close_iff (hcard j hd.1) hm hml).2 ⟨K, hd.2, hxK⟩)
  obtain ⟨ho, hc⟩ := (nodePair_inv H).unc x hunc
  refine ⟨ho, fun j hj K hK => ?_⟩
  obtain ⟨i, hi, hne, o, c⟩ := (H.faces j hj K hK).2 x (hunc j K ⟨hj, hK⟩)
  exact ⟨i, hi, hne, by rw [ho]; exact o, hc i c (head_eq_of_out hne o)⟩

end Derived

end USOsuperpolynomial
