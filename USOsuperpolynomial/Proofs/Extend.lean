module

public import USOsuperpolynomial.Proofs.Family

/-! Observation 4: adding coordinates with preferred bits stays in the family. -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

theorem CertPair.ext' {P Q : CertPair ι} (h1 : ∀ x i, P.out x i = Q.out x i)
    (h2 : ∀ x i, P.cert x i = Q.cert x i) : P = Q := by
  cases P; cases Q
  simp only [CertPair.mk.injEq]
  exact ⟨funext fun x => funext fun i => h1 x i, funext fun x => funext fun i => h2 x i⟩

theorem CFR.extend {I : Finset ι} {P : CertPair ι} (hP : CFR I P) (J : Finset ι)
    (hJ : Disjoint J I) (v : Vertex ι) : CFR (I ∪ J) (P.extend J v) := by
  induction hP with
  | uniform I w =>
    have : (CertPair.uniform I w).extend J v =
        CertPair.uniform (I ∪ J) (fun i => if i ∈ J then v i else w i) := by
      apply CertPair.ext'
      · intro x i
        by_cases hi : i ∈ J <;> simp [CertPair.extend, CertPair.uniform, hi]
      · intro x i
        by_cases hi : i ∈ J <;> simp [CertPair.extend, CertPair.uniform, hi]
    rw [this]
    exact CFR.uniform _ _
  | @replace I E A B u hE hA hc hB ihA ihB =>
    have hJE : ∀ i, i ∈ J → i ∉ E := fun i hi hiE =>
      (Finset.disjoint_left.1 hJ hi) (hE hiE)
    have hset : (I \ E) ∪ J = (I ∪ J) \ E := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr h, hJE i h⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
    have hB' : CFR ((I ∪ J) \ E) (B.extend J v) := by
      rw [← hset]
      exact ihB (Finset.disjoint_of_subset_right Finset.sdiff_subset hJ)
    have hA' := ihA hJ
    have hc' : (A.extend J v).CertifiedFace E u := by
      intro x hx i hi
      have hiJ : i ∉ J := fun h => hJE i h hi
      simpa [CertPair.extend, hiJ] using hc x hx i hi
    have : (A.replace E u B).extend J v = (A.extend J v).replace E u (B.extend J v) := by
      apply CertPair.ext'
      · intro x i
        by_cases hi : i ∈ J <;> simp [CertPair.extend, CertPair.replace, hi]
      · intro x i
        by_cases hi : i ∈ J
        · have hiE := hJE i hi
          simp [CertPair.extend, CertPair.replace, hi, hiE]
        · simp [CertPair.extend, CertPair.replace, CertPair.head, hi]
    rw [this]
    exact CFR.replace u (hE.trans Finset.subset_union_left) hA' hc' hB'

end USOsuperpolynomial
