module

public import USOsuperpolynomial.Proofs.Basic

/-! Invariants of the certified face-replacement family: every member of `R(I)`
ignores the coordinates outside `I`, has a symmetric certificate, satisfies the
Szabó–Welzl pair condition on `I` (hence is a USO of `Q_I`) and is acyclic. -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

/-- The invariants carried through the inductive definition of `CFR`. -/
structure Good (I : Finset ι) (P : CertPair ι) : Prop where
  out_off : ∀ x, ∀ i ∉ I, P.out x i = false
  cert_off : ∀ x, ∀ i ∉ I, P.cert x i = false
  out_congr : ∀ x y, (∀ i ∈ I, x i = y i) → P.out x = P.out y
  cert_congr : ∀ x y, (∀ i ∈ I, x i = y i) → P.cert x = P.cert y
  sw : ∀ x y, (∃ i ∈ I, x i ≠ y i) → ∃ i ∈ I, x i ≠ y i ∧ P.out x i ≠ P.out y i
  cert_symm : ∀ x i, P.cert (flip x i) i = P.cert x i
  acyclic : IsAcyclic P.out

namespace Good

variable {I E : Finset ι} {P A B : CertPair ι} {u : Vertex ι}

theorem orient (h : Good I P) (x : Vertex ι) {i : ι} (hi : i ∈ I) :
    P.out (flip x i) i = !P.out x i := by
  obtain ⟨j, -, hj, ho⟩ := h.sw x (flip x i) ⟨i, hi, by simp⟩
  have : j = i := by
    by_contra hne
    exact hj (by rw [flip_ne x hne])
  subst this
  cases h1 : P.out x j <;> cases h2 : P.out (flip x j) j <;> simp_all

theorem head_flip (h : Good I P) (x : Vertex ι) {i : ι} (hi : i ∈ I) :
    P.head (flip x i) i = P.head x i := by
  simp only [CertPair.head, h.orient x hi, flip_same]
  cases P.out x i <;> simp

/-- Every vertex outside a certified face has an outgoing edge toward the face. -/
theorem escape (h : Good I P) (hE : E ⊆ I) (hc : P.CertifiedFace E u) {y : Vertex ι}
    (hy : ¬InFace E u y) : ∃ i ∈ E, y i ≠ u i ∧ P.out y i = true := by
  let y' : Vertex ι := fun i => if i ∈ E then u i else y i
  have hy' : InFace E u y' := fun i hi => by simp [y', hi]
  have hne : ∃ i ∈ I, y i ≠ y' i := by
    simp only [InFace, not_forall] at hy
    obtain ⟨i, hi, hne⟩ := hy
    exact ⟨i, hE hi, by simpa [y', hi] using hne⟩
  obtain ⟨i, -, hi, ho⟩ := h.sw y y' hne
  have hiE : i ∈ E := by
    by_contra hn
    exact hi (by simp [y', hn])
  refine ⟨i, hiE, by simpa [y', hiE] using hi, ?_⟩
  rw [(hc y' hy' i hiE).2] at ho
  simpa using ho

end Good

theorem good_uniform (I : Finset ι) (v : Vertex ι) : Good I (CertPair.uniform I v) where
  out_off x i hi := by simp [CertPair.uniform, hi]
  cert_off x i hi := by simp [CertPair.uniform, hi]
  out_congr x y h := by
    funext i
    by_cases hi : i ∈ I
    · simp [CertPair.uniform, hi, h i hi]
    · simp [CertPair.uniform, hi]
  cert_congr x y _ := rfl
  sw x y := by
    rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, hne, ?_⟩
    simp only [CertPair.uniform, hi, decide_true, Bool.true_and]
    cases hx : x i <;> cases hy : y i <;> cases hv : v i <;> simp_all
  cert_symm x i := rfl
  acyclic := by
    intro x hx
    have key : ∀ a b, Relation.TransGen (Step (CertPair.uniform I v).out) a b →
        (I.filter fun i => b i ≠ v i).card < (I.filter fun i => a i ≠ v i).card := by
      have step : ∀ a b, Step (CertPair.uniform I v).out a b →
          (I.filter fun i => b i ≠ v i).card < (I.filter fun i => a i ≠ v i).card := by
        rintro a b ⟨i, ho, rfl⟩
        simp only [CertPair.uniform, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ho
        apply Finset.card_lt_card
        refine ⟨fun j hj => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hj ⊢
          refine ⟨hj.1, ?_⟩
          by_cases hji : j = i
          · subst hji
            exfalso; apply hj.2
            rw [flip_same]
            cases ha : a j <;> cases hv : v j <;> simp_all
          · rw [flip_ne a hji] at hj; exact hj.2
        · have : i ∈ I.filter fun j => flip a i j ≠ v j :=
            hsub (by simp [Finset.mem_filter, ho.1, ho.2])
          simp only [Finset.mem_filter, flip_same] at this
          apply this.2
          cases ha : a i <;> cases hv : v i <;> simp_all
      intro a b hab
      induction hab with
      | single h => exact step _ _ h
      | tail _ h ih => exact lt_trans (step _ _ h) ih
    exact lt_irrefl _ (key x x hx)

theorem good_replace {I E : Finset ι} {A B : CertPair ι} (u : Vertex ι) (hE : E ⊆ I)
    (hA : Good I A) (hc : A.CertifiedFace E u) (hB : Good (I \ E) B) :
    Good I (A.replace E u B) := by
  have hBoff : ∀ x i, i ∉ E → i ∉ I → B.out x i = false ∧ B.cert x i = false := fun x i _ hI =>
    ⟨hB.out_off x i (by simp [hI]), hB.cert_off x i (by simp [hI])⟩
  have hface : ∀ x y : Vertex ι, (∀ i ∈ I, x i = y i) → (InFace E u x ↔ InFace E u y) := by
    intro x y h
    constructor <;> intro hx i hi
    · rw [← h i (hE hi)]; exact hx i hi
    · rw [h i (hE hi)]; exact hx i hi
  have hflip : ∀ (x y : Vertex ι) (i : ι), (∀ j ∈ I, x j = y j) →
      ∀ j ∈ I, flip x i j = flip y i j := by
    intro x y i h j hj
    by_cases hji : j = i
    · subst hji; simp [h j hj]
    · simp [flip_ne _ hji, h j hj]
  -- single steps
  have step_in : ∀ x y, Step (A.replace E u B).out x y → InFace E u x →
      InFace E u y ∧ Step B.out x y := by
    rintro x y ⟨i, ho, rfl⟩ hx
    have hi : i ∉ E := by
      intro hi
      rw [CertPair.replace_out_in_mem hx hi, (hc x hx i hi).2] at ho
      exact absurd ho (by simp)
    rw [CertPair.replace_out_in hx hi] at ho
    exact ⟨(inFace_flip_of_notMem hi).2 hx, i, ho, rfl⟩
  have step_out : ∀ x y, Step (A.replace E u B).out x y → ¬InFace E u y →
      ¬InFace E u x ∧ Step A.out x y := by
    intro x y hs hy
    have hx : ¬InFace E u x := fun hx => hy (step_in x y hs hx).1
    obtain ⟨i, ho, rfl⟩ := hs
    rw [CertPair.replace_out_out hx] at ho
    exact ⟨hx, i, ho, rfl⟩
  refine
    { out_off := ?_, cert_off := ?_, out_congr := ?_, cert_congr := ?_, sw := ?_,
      cert_symm := ?_, acyclic := ?_ }
  · intro x i hi
    have hiE : i ∉ E := fun h => hi (hE h)
    by_cases hx : InFace E u x
    · rw [CertPair.replace_out_in hx hiE]; exact (hBoff x i hiE hi).1
    · rw [CertPair.replace_out_out hx]; exact hA.out_off x i hi
  · intro x i hi
    have hiE : i ∉ E := fun h => hi (hE h)
    by_cases hx : InFace E u x
    · rw [CertPair.replace_cert_in hx hiE]; exact (hBoff x i hiE hi).2
    · have hf : ¬InFace E u (flip x i) := fun h => hx ((inFace_flip_of_notMem hiE).1 h)
      rw [CertPair.replace_cert_out_out hx hf, hA.cert_off x i hi]; rfl
  · intro x y h
    funext i
    have hBxy : B.out x = B.out y := hB.out_congr x y fun j hj => h j (Finset.mem_sdiff.1 hj).1
    have hAxy : A.out x = A.out y := hA.out_congr x y h
    have h1 := hface x y h
    have h2 := hface _ _ (hflip x y i h)
    simp only [CertPair.replace, h1, h2, hBxy, hAxy]
  · intro x y h
    funext i
    have hBxy : B.cert x = B.cert y := hB.cert_congr x y fun j hj => h j (Finset.mem_sdiff.1 hj).1
    have hAxy : A.cert x = A.cert y := hA.cert_congr x y h
    have hAo : A.out x = A.out y := hA.out_congr x y h
    have h1 := hface x y h
    have h2 := hface _ _ (hflip x y i h)
    by_cases hi : i ∈ I
    · simp only [CertPair.replace, CertPair.head, h1, h2, hBxy, hAxy, hAo, h i hi]
    · have hiE : i ∉ E := fun h => hi (hE h)
      simp only [CertPair.replace, h1, h2, hBxy, hAxy, hiE, decide_false, Bool.false_and,
        Bool.not_false, Bool.and_true]
  · rintro x y hxy
    by_cases hx : InFace E u x <;> by_cases hy : InFace E u y
    · have : ∃ i ∈ I \ E, x i ≠ y i := by
        obtain ⟨i, hi, hne⟩ := hxy
        refine ⟨i, Finset.mem_sdiff.2 ⟨hi, fun hiE => hne ?_⟩, hne⟩
        rw [hx i hiE, hy i hiE]
      obtain ⟨i, hi, hne, ho⟩ := hB.sw x y this
      obtain ⟨hiI, hiE⟩ := Finset.mem_sdiff.1 hi
      exact ⟨i, hiI, hne, by rwa [CertPair.replace_out_in hx hiE, CertPair.replace_out_in hy hiE]⟩
    · obtain ⟨i, hiE, hne, ho⟩ := hA.escape hE hc hy
      refine ⟨i, hE hiE, ?_, ?_⟩
      · rw [hx i hiE]; exact fun h => hne h.symm
      · rw [CertPair.replace_out_in_mem hx hiE, CertPair.replace_out_out hy, (hc x hx i hiE).2, ho]
        simp
    · obtain ⟨i, hiE, hne, ho⟩ := hA.escape hE hc hx
      refine ⟨i, hE hiE, ?_, ?_⟩
      · rw [hy i hiE]; exact hne
      · rw [CertPair.replace_out_in_mem hy hiE, CertPair.replace_out_out hx, (hc y hy i hiE).2, ho]
        simp
    · obtain ⟨i, hi, hne, ho⟩ := hA.sw x y hxy
      exact ⟨i, hi, hne, by rwa [CertPair.replace_out_out hx, CertPair.replace_out_out hy]⟩
  · intro x i
    by_cases hi : i ∈ E
    · by_cases hx : InFace E u x
      · have hf := not_inFace_flip_of_mem (u := u) hi hx
        rw [CertPair.replace_cert_in_mem hx hi, CertPair.replace_cert_out_in hf (by simpa using hx),
          hA.cert_symm]
      · by_cases hf : InFace E u (flip x i)
        · rw [CertPair.replace_cert_in_mem hf hi, CertPair.replace_cert_out_in hx hf, hA.cert_symm]
        · rw [CertPair.replace_cert_out_out hf (by simpa using hx),
            CertPair.replace_cert_out_out hx hf, hA.cert_symm, hA.head_flip x (hE hi)]
    · by_cases hx : InFace E u x
      · have hf := (inFace_flip_of_notMem (x := x) (u := u) hi).2 hx
        rw [CertPair.replace_cert_in hx hi, CertPair.replace_cert_in hf hi, hB.cert_symm]
      · have hf : ¬InFace E u (flip x i) := fun h => hx ((inFace_flip_of_notMem hi).1 h)
        rw [CertPair.replace_cert_out_out hf (by simpa using hx),
          CertPair.replace_cert_out_out hx hf, hA.cert_symm]
        simp [hi]
  · intro x hx
    have key : ∀ a b, Relation.TransGen (Step (A.replace E u B).out) a b →
        (InFace E u a → InFace E u b ∧ Relation.TransGen (Step B.out) a b) ∧
        (¬InFace E u b → Relation.TransGen (Step A.out) a b) := by
      intro a b hab
      induction hab with
      | single h =>
        exact ⟨fun ha => ⟨(step_in _ _ h ha).1, .single (step_in _ _ h ha).2⟩,
          fun hb => .single (step_out _ _ h hb).2⟩
      | tail _ h ih =>
        refine ⟨fun ha => ?_, fun hc' => ?_⟩
        · obtain ⟨hb, hab⟩ := ih.1 ha
          exact ⟨(step_in _ _ h hb).1, .tail hab (step_in _ _ h hb).2⟩
        · obtain ⟨hb, hs⟩ := step_out _ _ h hc'
          exact .tail (ih.2 hb) hs
    by_cases hF : InFace E u x
    · exact hB.acyclic x ((key x x hx).1 hF).2
    · exact hA.acyclic x ((key x x hx).2 hF)

theorem CFR.good {I : Finset ι} {P : CertPair ι} (h : CFR I P) : Good I P := by
  induction h with
  | uniform I v => exact good_uniform I v
  | replace u hE _ hc _ ihA ihB => exact good_replace u hE ihA hc ihB

/-- The pair condition on `I` gives a unique sink in every face of `Q_I`. -/
theorem Good.isUSOOn {I : Finset ι} {P : CertPair ι} (h : Good I P) : IsUSOOn I P.out := by
  classical
  refine ⟨h.out_off, h.out_congr, fun x i hi => h.orient x hi, fun D v => ?_⟩
  let T := {i // i ∈ I \ D}
  let ext : (T → Bool) → Vertex ι := fun z i => if hi : i ∈ I \ D then z ⟨i, hi⟩ else v i
  let f : (T → Bool) → (T → Bool) := fun z i => P.out (ext z) i.1
  have hfix : ∀ z i, i ∈ D ∨ i ∉ I → ext z i = v i := by
    intro z i hi
    have : i ∉ I \ D := by
      rw [Finset.mem_sdiff]; rintro ⟨h1, h2⟩; exact hi.elim h2 (fun h => h h1)
    simp only [ext, dif_neg this]
  have uniq : ∀ x y : Vertex ι, (∀ i, i ∈ D ∨ i ∉ I → x i = y i) →
      (∀ i ∈ I \ D, P.out x i = P.out y i) → x = y := by
    intro x y hfixed hout
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hjI : j ∈ I := by
      by_contra hn; exact hj (hfixed j (Or.inr hn))
    obtain ⟨i, hiI, hi, ho⟩ := h.sw x y ⟨j, hjI, hj⟩
    have hiD : i ∉ D := fun hd => hi (hfixed i (Or.inl hd))
    exact ho (hout i (Finset.mem_sdiff.2 ⟨hiI, hiD⟩))
  have inj : Function.Injective f := by
    intro z w e
    have : ext z = ext w := by
      apply uniq
      · intro i hi; rw [hfix z i hi, hfix w i hi]
      · intro i hi; exact congrFun e ⟨i, hi⟩
    funext i
    have := congrFun this i.1
    simp only [ext, dif_pos i.2] at this
    exact this
  obtain ⟨z, hz⟩ := (Finite.surjective_of_injective inj) (fun _ => false)
  refine ⟨ext z, ⟨hfix z, fun i hi => ?_⟩, ?_⟩
  · by_cases hiI : i ∈ I
    · exact congrFun hz ⟨i, Finset.mem_sdiff.2 ⟨hiI, hi⟩⟩
    · exact h.out_off _ i hiI
  · rintro y ⟨hy1, hy2⟩
    apply uniq
    · intro i hi; rw [hy1 i hi, hfix z i hi]
    · intro i hi
      rw [hy2 i (Finset.mem_sdiff.1 hi).2]
      exact (congrFun hz ⟨i, hi⟩).symm

theorem isUSOOn_univ_iff [Fintype ι] (s : Outmap ι) : IsUSOOn Finset.univ s ↔ IsUSO s := by
  constructor
  · rintro ⟨-, -, h3, h4⟩
    refine ⟨fun x i => h3 x i (Finset.mem_univ i), fun D v => ?_⟩
    simpa [InFace] using h4 D v
  · rintro ⟨h1, h2⟩
    refine ⟨fun x i hi => absurd (Finset.mem_univ i) hi, fun x y h => ?_, fun x i _ => h1 x i,
      fun D v => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · simpa [InFace] using h2 D v

end USOsuperpolynomial
