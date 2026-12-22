module

public import USOsuperpolynomial.Proofs.Family

/-! Lemma 5 (placing faces while preserving query answers).

The single-face statement `Placed` is the strengthened statement of the paper's
proof: in addition to the two conclusions of the lemma, every certified edge
pointing toward a chosen vertex `w` of the face keeps its direction and its
certification. -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

namespace CertPair

theorem head_congr {P Q : CertPair ι} {x : Vertex ι} {i : ι} (h : P.out x i = Q.out x i) :
    P.head x i = Q.head x i := by simp [head, h]

theorem uniform_head {I : Finset ι} {u x : Vertex ι} {i : ι} (hi : i ∈ I) :
    (uniform I u).head x i = u i := by
  simp only [head, uniform, hi, decide_true, Bool.true_and]
  cases hx : x i <;> cases hu : u i <;> simp

/-- After a replacement of `F(E, u)`, every certified edge in a coordinate of `E`
points toward `u`. -/
theorem replace_head_toward {I E : Finset ι} {A B : CertPair ι} {u x : Vertex ι} {i : ι}
    (gA : Good I A) (hE : E ⊆ I) (hc : A.CertifiedFace E u)
    (c : (A.replace E u B).cert x i = true) (hiE : i ∈ E) :
    (A.replace E u B).head x i = u i := by
  by_cases hx : InFace E u x
  · rw [head_congr (replace_out_in_mem hx hiE)]
    exact head_eq_of_not_out (hx i hiE) (hc x hx i hiE).2
  · rw [head_congr (replace_out_out hx)]
    by_cases hf : InFace E u (flip x i)
    · have o : A.out x i = true := by
        have := gA.orient (flip x i) (hE hiE)
        rw [flip_flip, (hc _ hf i hiE).2] at this
        simpa using this
      have hne : x i ≠ u i := by
        have := hf i hiE
        rw [flip_same] at this
        intro h
        rw [h] at this
        cases hu : u i <;> simp [hu] at this
      exact head_eq_of_out hne o
    · rw [replace_cert_out_out hx hf] at c
      simp [hiE] at c
      exact c.2

end CertPair

open CertPair

/-- The strengthened single-face statement in the proof of Lemma 5. -/
def Placed (I : Finset ι) (P : CertPair ι) (D : Finset ι) (v w : Vertex ι) : Prop :=
  ∃ P' : CertPair ι, CFR I P' ∧ P'.CertifiedFace D v ∧
    (∀ x, ¬InFace D v x → P'.HasEscape D v x) ∧
    (∀ x, P.HasEscape D v x → P'.out x = P.out x) ∧
    (∀ x i, P.cert x i = true → P.head x i = w i →
      P'.cert x i = true ∧ P'.out x i = P.out x i)

theorem exists_mem_ne_of_not_inFace {D : Finset ι} {v x : Vertex ι} (h : ¬InFace D v x) :
    ∃ i ∈ D, x i ≠ v i := by
  simp only [InFace, not_forall] at h
  obtain ⟨i, hi, hne⟩ := h
  exact ⟨i, hi, hne⟩

/-- The two cases of the proof: if `v` and `u` agree on `D ∩ E`, the first case
(`hA`) applies; otherwise the conflicting coordinates are removed, the first case
is applied to `G = F(K, v)`, and `G` is replaced by the uniform orientation
toward `w`. -/
theorem conflict_step {I E : Finset ι} {P : CertPair ι} {u : Vertex ι} (hP : CFR I P)
    (hU : ∀ x i, P.cert x i = true → i ∈ E → P.head x i = u i)
    (hA : ∀ (K : Finset ι) (v w : Vertex ι), K ⊆ I → InFace K v w →
      (∀ i ∈ K, i ∈ E → v i = u i) → Placed I P K v w)
    (D : Finset ι) (v w : Vertex ι) (hD : D ⊆ I) (hw : InFace D v w) : Placed I P D v w := by
  classical
  -- first case of the paper: no conflicting coordinate
  by_cases hall : ∀ i ∈ D, i ∈ E → v i = u i
  · exact hA D v w hD hw hall
  -- second case: remove the conflicting coordinates
  let K := D.filter (fun i => ¬(i ∈ E ∧ v i ≠ u i))
  have hKD : K ⊆ D := Finset.filter_subset _ _
  have hKagree : ∀ i ∈ K, i ∈ E → v i = u i := by
    intro i hi hiE
    have := (Finset.mem_filter.1 hi).2
    by_contra hne
    exact this ⟨hiE, hne⟩
  have hnotK : ∀ i ∈ D, i ∉ K → i ∈ E ∧ v i ≠ u i := by
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_filter.2 ⟨hi, h⟩)
  obtain ⟨P₁, hP₁, h1, h2, h3, h4⟩ := hA K v w (hKD.trans hD) (inFace_mono hKD hw) hKagree
  refine ⟨P₁.replace K v (CertPair.uniform (I \ K) w),
    CFR.replace v (hKD.trans hD) hP₁ h1 (CFR.uniform _ _), ?_, ?_, ?_, ?_⟩
  · intro x hx i hi
    have hxG : InFace K v x := inFace_mono hKD hx
    by_cases hiK : i ∈ K
    · rw [replace_cert_in_mem hxG hiK, replace_out_in_mem hxG hiK]; exact h1 x hxG i hiK
    · rw [replace_cert_in hxG hiK, replace_out_in hxG hiK]
      have hiI := hD hi
      have : x i = w i := by rw [hx i hi, hw i hi]
      simp [CertPair.uniform, hiI, hiK, this]
  · intro x hx
    by_cases hxG : InFace K v x
    · obtain ⟨i, hi, hne⟩ := exists_mem_ne_of_not_inFace hx
      have hiK : i ∉ K := fun h => hne (hxG i h)
      refine ⟨i, hi, hne, ?_, ?_⟩
      · rw [replace_out_in hxG hiK]
        have : x i ≠ w i := by rw [hw i hi]; exact hne
        simp [CertPair.uniform, hD hi, hiK, this]
      · rw [replace_cert_in hxG hiK]; simp [CertPair.uniform, hD hi, hiK]
    · obtain ⟨i, hi, hne, ho, hc⟩ := h2 x hxG
      refine ⟨i, hKD hi, hne, ?_, ?_⟩
      · rw [replace_out_out hxG]; exact ho
      · exact replace_cert_out_keep hxG hc (fun _ => head_eq_of_out hne ho)
  · rintro x ⟨i, hi, hne, ho, hc⟩
    have hiK : i ∈ K := by
      by_contra hn
      obtain ⟨hiE, hvu⟩ := hnotK i hi hn
      have := hU x i hc hiE
      rw [head_eq_of_out hne ho] at this
      exact hvu this
    have hxG : ¬InFace K v x := fun h => hne (h i hiK)
    have := h3 x ⟨i, hiK, hne, ho, hc⟩
    funext j
    rw [replace_out_out hxG]; exact congrFun this j
  · intro x i hc hh
    obtain ⟨hc1, ho1⟩ := h4 x i hc hh
    by_cases hxG : InFace K v x
    · by_cases hiK : i ∈ K
      · rw [replace_cert_in_mem hxG hiK, replace_out_in_mem hxG hiK]; exact ⟨hc1, ho1⟩
      · have hiI : i ∈ I := by
          by_contra hn
          rw [hP.good.cert_off x i hn] at hc
          exact absurd hc (by simp)
        rw [replace_cert_in hxG hiK, replace_out_in hxG hiK]
        refine ⟨by simp [CertPair.uniform, hiI, hiK], ?_⟩
        simp only [CertPair.head] at hh
        cases hxo : P.out x i <;> cases hxi : x i <;> cases hwi : w i <;>
          simp_all [CertPair.uniform]
    · refine ⟨replace_cert_out_keep hxG hc1 (fun hiK => ?_), by
        rw [replace_out_out hxG]; exact ho1⟩
      rw [head_congr ho1, hh]; exact hw i (hKD hiK)

/-- The single-face statement, by induction on the construction of the pair. -/
theorem placed_single {I : Finset ι} {P : CertPair ι} (hP : CFR I P) :
    ∀ (D : Finset ι) (v w : Vertex ι), D ⊆ I → InFace D v w → Placed I P D v w := by
  induction hP with
  | uniform I u =>
    intro D v w hD hw
    refine conflict_step (E := I) (u := u) (CFR.uniform I u) ?_ ?_ D v w hD hw
    · intro x i _ hi; exact uniform_head hi
    · intro K v w hK _ hag
      refine ⟨CertPair.uniform I u, CFR.uniform I u, ?_, ?_, fun _ _ => rfl,
        fun _ _ hc _ => ⟨hc, rfl⟩⟩
      · intro x hx i hi
        have : x i = u i := by rw [hx i hi, hag i hi (hK hi)]
        simp [CertPair.uniform, hK hi, this]
      · intro x hx
        obtain ⟨i, hi, hne⟩ := exists_mem_ne_of_not_inFace hx
        have : x i ≠ u i := by rw [← hag i hi (hK hi)]; exact hne
        exact ⟨i, hi, hne, by simp [CertPair.uniform, hK hi, this],
          by simp [CertPair.uniform, hK hi]⟩
  | @replace I E A B u hE hA hc hB ihA ihB =>
    intro D v w hD hw
    have gA := hA.good
    have hPm : CFR I (A.replace E u B) := CFR.replace u hE hA hc hB
    have hU : ∀ x i, (A.replace E u B).cert x i = true → i ∈ E →
        (A.replace E u B).head x i = u i :=
      fun x i c hiE => replace_head_toward gA hE hc c hiE
    refine conflict_step hPm hU ?_ D v w hD hw
    clear hw hD w v D
    intro D v w hD hw hag
    let w' : Vertex ι := fun i => if i ∈ E then u i else w i
    have hw' : InFace D v w' := by
      intro i hi
      by_cases hiE : i ∈ E
      · simp only [w', hiE, if_true]; exact (hag i hi hiE).symm
      · simp only [w', hiE, if_false]; exact hw i hi
    obtain ⟨A', hA', a1, a2, a3, a4⟩ := ihA D v w' hD hw'
    have hDE : D \ E ⊆ I \ E := Finset.sdiff_subset_sdiff hD (Finset.Subset.refl _)
    obtain ⟨B', hB', b1, b2, b3, b4⟩ :=
      ihB (D \ E) v w hDE (inFace_mono Finset.sdiff_subset hw)
    have hR : A'.CertifiedFace E u := by
      intro x hx i hi
      obtain ⟨c, o⟩ := hc x hx i hi
      have hh : A.head x i = w' i := by simp [CertPair.head, o, w', hi, hx i hi]
      obtain ⟨c', o'⟩ := a4 x i c hh
      exact ⟨c', o'.trans o⟩
    refine ⟨A'.replace E u B', CFR.replace u hE hA' hR hB', ?_, ?_, ?_, ?_⟩
    · intro x hx i hi
      by_cases hxR : InFace E u x
      · by_cases hiE : i ∈ E
        · rw [replace_cert_in_mem hxR hiE, replace_out_in_mem hxR hiE]; exact hR x hxR i hiE
        · rw [replace_cert_in hxR hiE, replace_out_in hxR hiE]
          exact b1 x (inFace_mono Finset.sdiff_subset hx) i (Finset.mem_sdiff.2 ⟨hi, hiE⟩)
      · obtain ⟨c, o⟩ := a1 x hx i hi
        refine ⟨replace_cert_out_keep hxR c (fun hiE => ?_), by
          rw [replace_out_out hxR]; exact o⟩
        rw [head_eq_of_not_out (hx i hi) o]; exact hag i hi hiE
    · intro x hx
      by_cases hxR : InFace E u x
      · have : ¬InFace (D \ E) v x := by
          intro h
          apply hx
          intro i hi
          by_cases hiE : i ∈ E
          · rw [hxR i hiE]; exact (hag i hi hiE).symm
          · exact h i (Finset.mem_sdiff.2 ⟨hi, hiE⟩)
        obtain ⟨i, hi, hne, o, c⟩ := b2 x this
        obtain ⟨hiD, hiE⟩ := Finset.mem_sdiff.1 hi
        exact ⟨i, hiD, hne, by rw [replace_out_in hxR hiE]; exact o,
          by rw [replace_cert_in hxR hiE]; exact c⟩
      · obtain ⟨i, hi, hne, o, c⟩ := a2 x hx
        exact ⟨i, hi, hne, by rw [replace_out_out hxR]; exact o,
          replace_cert_out_keep hxR c (fun hiE => by
            rw [head_eq_of_out hne o]; exact hag i hi hiE)⟩
    · rintro x ⟨i, hi, hne, o, c⟩
      by_cases hxR : InFace E u x
      · have hiE : i ∉ E := fun hiE => hne (by rw [hxR i hiE]; exact (hag i hi hiE).symm)
        rw [replace_out_in hxR hiE] at o
        rw [replace_cert_in hxR hiE] at c
        have hb := b3 x ⟨i, Finset.mem_sdiff.2 ⟨hi, hiE⟩, hne, o, c⟩
        funext j
        by_cases hjE : j ∈ E
        · rw [replace_out_in_mem hxR hjE, replace_out_in_mem hxR hjE, (hR x hxR j hjE).2,
            (hc x hxR j hjE).2]
        · rw [replace_out_in hxR hjE, replace_out_in hxR hjE]; exact congrFun hb j
      · rw [replace_out_out hxR] at o
        have c' := replace_cert_out_le hxR c
        have ha := a3 x ⟨i, hi, hne, o, c'⟩
        funext j
        rw [replace_out_out hxR, replace_out_out hxR]; exact congrFun ha j
    · intro x i c hh
      by_cases hxR : InFace E u x
      · by_cases hiE : i ∈ E
        · rw [replace_cert_in_mem hxR hiE, replace_out_in_mem hxR hiE,
            replace_out_in_mem hxR hiE]
          exact ⟨(hR x hxR i hiE).1, by rw [(hR x hxR i hiE).2, (hc x hxR i hiE).2]⟩
        · rw [replace_cert_in hxR hiE] at c
          have hh' : B.head x i = w i := by
            rw [← hh]; exact head_congr (replace_out_in hxR hiE).symm
          obtain ⟨c', o'⟩ := b4 x i c hh'
          rw [replace_cert_in hxR hiE, replace_out_in hxR hiE, replace_out_in hxR hiE]
          exact ⟨c', o'⟩
      · have hhA : (A.replace E u B).head x i = A.head x i :=
          head_congr (replace_out_out hxR)
        have cA := replace_cert_out_le hxR c
        have hw'i : A.head x i = w' i := by
          by_cases hiE : i ∈ E
          · rw [← hhA, hU x i c hiE]; simp [w', hiE]
          · rw [← hhA, hh]; simp [w', hiE]
        obtain ⟨c', o'⟩ := a4 x i cA hw'i
        refine ⟨replace_cert_out_keep hxR c' (fun hiE => ?_), by
          rw [replace_out_out hxR, replace_out_out hxR]; exact o'⟩
        rw [head_congr o', ← hhA]; exact hU x i c hiE

/-- Lemma 5, with the additional conclusion (used for the induction over the
faces) that every certified edge pointing toward `v` is preserved. -/
theorem place_faces_strong {I : Finset ι} (v : Vertex ι) (Ds : List (Finset ι)) :
    ∀ {P : CertPair ι}, CFR I P → (∀ D ∈ Ds, D ⊆ I) →
    ∃ P' : CertPair ι, CFR I P' ∧
      (∀ D ∈ Ds, P'.CertifiedFace D v ∧ ∀ x, ¬InFace D v x → P'.HasEscape D v x) ∧
      (∀ x, (∀ D ∈ Ds, P.HasEscape D v x) → P'.out x = P.out x) ∧
      (∀ x i, P.cert x i = true → P.head x i = v i →
        P'.cert x i = true ∧ P'.out x i = P.out x i) := by
  induction Ds with
  | nil =>
    intro P hP _
    exact ⟨P, hP, by simp, fun _ _ => rfl, fun _ _ hc _ => ⟨hc, rfl⟩⟩
  | cons D rest ih =>
    intro P hP hDs
    obtain ⟨P₁, hP₁, s1, s2, s3, s4⟩ :=
      placed_single hP D v v (hDs D (by simp)) (fun _ _ => rfl)
    obtain ⟨P', hP', r1, r3, r4⟩ := ih hP₁ (fun D' hD' => hDs D' (by simp [hD']))
    refine ⟨P', hP', ?_, ?_, ?_⟩
    · intro D' hD'
      rcases List.mem_cons.1 hD' with rfl | hmem
      · refine ⟨fun x hx i hi => ?_, fun x hx => ?_⟩
        · obtain ⟨c, o⟩ := s1 x hx i hi
          obtain ⟨c', o'⟩ := r4 x i c (head_eq_of_not_out (hx i hi) o)
          exact ⟨c', o'.trans o⟩
        · obtain ⟨i, hi, hne, o, c⟩ := s2 x hx
          obtain ⟨c', o'⟩ := r4 x i c (head_eq_of_out hne o)
          exact ⟨i, hi, hne, o'.trans o, c'⟩
      · exact r1 D' hmem
    · intro x hx
      have h1 : P₁.out x = P.out x := s3 x (hx D (by simp))
      have h2 : ∀ D' ∈ rest, P₁.HasEscape D' v x := by
        intro D' hD'
        obtain ⟨i, hi, hne, o, c⟩ := hx D' (by simp [hD'])
        obtain ⟨c', o'⟩ := s4 x i c (head_eq_of_out hne o)
        exact ⟨i, hi, hne, o'.trans o, c'⟩
      rw [r3 x h2, h1]
    · intro x i c hh
      obtain ⟨c1, o1⟩ := s4 x i c hh
      obtain ⟨c2, o2⟩ := r4 x i c1 (by rw [head_congr o1]; exact hh)
      exact ⟨c2, o2.trans o1⟩

end USOsuperpolynomial
