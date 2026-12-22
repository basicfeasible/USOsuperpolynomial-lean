module

public import USOsuperpolynomial.Defs.CertifiedFamily

/-! Elementary facts about `flip`, faces and the replacement operation. -/

@[expose] public section

namespace USOsuperpolynomial

variable {ι : Type*} [DecidableEq ι]

@[simp] theorem flip_same (x : Vertex ι) (i : ι) : flip x i i = !x i := by simp [flip]

@[simp] theorem flip_ne (x : Vertex ι) {i j : ι} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip (x : Vertex ι) (i : ι) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flip_ne_self (x : Vertex ι) (i : ι) : flip x i ≠ x := by
  intro h
  have := congrFun h i
  simp at this

theorem inFace_flip_of_notMem {E : Finset ι} {u x : Vertex ι} {i : ι} (h : i ∉ E) :
    InFace E u (flip x i) ↔ InFace E u x := by
  constructor <;> intro hx j hj
  · have hji : j ≠ i := fun e => h (e ▸ hj)
    have := hx j hj
    rwa [flip_ne x hji] at this
  · have hji : j ≠ i := fun e => h (e ▸ hj)
    rw [flip_ne x hji]; exact hx j hj

theorem not_inFace_flip_of_mem {E : Finset ι} {u x : Vertex ι} {i : ι} (h : i ∈ E)
    (hx : InFace E u x) : ¬InFace E u (flip x i) := by
  intro hf
  have := hf i h
  rw [flip_same, hx i h] at this
  cases hu : u i <;> simp [hu] at this

theorem inFace_mono {D K : Finset ι} {v x : Vertex ι} (h : K ⊆ D) (hx : InFace D v x) :
    InFace K v x := fun i hi => hx i (h hi)

namespace CertPair

variable {P B : CertPair ι} {E : Finset ι} {u x : Vertex ι} {i : ι}

theorem replace_out_in (hx : InFace E u x) (hi : i ∉ E) :
    (P.replace E u B).out x i = B.out x i := by
  simp [replace, hx, inFace_flip_of_notMem hi]

theorem replace_out_in_mem (hx : InFace E u x) (hi : i ∈ E) :
    (P.replace E u B).out x i = P.out x i := by
  simp [replace, not_inFace_flip_of_mem hi hx]

theorem replace_out_out (hx : ¬InFace E u x) : (P.replace E u B).out x i = P.out x i := by
  simp [replace, hx]

theorem replace_cert_in (hx : InFace E u x) (hi : i ∉ E) :
    (P.replace E u B).cert x i = B.cert x i := by
  simp [replace, hx, inFace_flip_of_notMem hi]

theorem replace_cert_in_mem (hx : InFace E u x) (hi : i ∈ E) :
    (P.replace E u B).cert x i = P.cert x i := by
  simp [replace, hx, not_inFace_flip_of_mem hi hx]

theorem replace_cert_out_in (hx : ¬InFace E u x) (hf : InFace E u (flip x i)) :
    (P.replace E u B).cert x i = P.cert x i := by
  simp [replace, hx, hf]

theorem replace_cert_out_out (hx : ¬InFace E u x) (hf : ¬InFace E u (flip x i)) :
    (P.replace E u B).cert x i =
      (P.cert x i && !(decide (i ∈ E) && (P.head x i != u i))) := by
  simp [replace, hx, hf]

/-- Outside the replaced face, a certified edge stays certified if it is not in a
fixed coordinate or if it points toward `u`. -/
theorem replace_cert_out_keep (hx : ¬InFace E u x) (hc : P.cert x i = true)
    (h : i ∈ E → P.head x i = u i) : (P.replace E u B).cert x i = true := by
  by_cases hf : InFace E u (flip x i)
  · rw [replace_cert_out_in hx hf, hc]
  · rw [replace_cert_out_out hx hf, hc]
    by_cases hi : i ∈ E
    · simp [h hi]
    · simp [hi]

/-- The replacement never certifies an edge outside the face. -/
theorem replace_cert_out_le (hx : ¬InFace E u x) (hc : (P.replace E u B).cert x i = true) :
    P.cert x i = true := by
  by_cases hf : InFace E u (flip x i)
  · rwa [replace_cert_out_in hx hf] at hc
  · rw [replace_cert_out_out hx hf] at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1

theorem head_eq_of_out {v : Vertex ι} (hne : x i ≠ v i) (ho : P.out x i = true) :
    P.head x i = v i := by
  simp only [head, ho, ite_true]
  cases hx : x i <;> cases hv : v i <;> simp_all

theorem head_eq_of_not_out {v : Vertex ι} (he : x i = v i) (ho : P.out x i = false) :
    P.head x i = v i := by
  simp [head, ho, he]

end CertPair

end USOsuperpolynomial
