import Inaba13.Six

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

def D : ℂ := ⟨Real.sqrt 3/2,1/2⟩
def E : ℂ := ⟨0,1⟩
def F : ℂ := ⟨-Real.sqrt 3/2,1/2⟩

lemma uD : ‖D‖ = 1 := sq_unit (by simp only [D]; nlinarith [rt])
lemma uE : ‖E‖ = 1 := sq_unit (by norm_num [E])
lemma uF : ‖F‖ = 1 := sq_unit (by simp only [F]; nlinarith [rt])

lemma uneg (n z : ℂ) : U (-n) z = - U n z := by simp [U]; ring
lemma vneg (n z : ℂ) : V (-n) z = - V n z := by simp [V]; ring

/-- Each of the six corner triangles has a distinct label. -/
def tag (z : ℂ) : Fin 6 :=
  if 0.5 < U A z then (if 0.5 < U B z then 0 else 5)
  else if U A z < -0.5 then (if U B z < -0.5 then 3 else 2)
  else if 0.5 < U B z then 1 else 4

def score (z : ℂ) (i : Fin 6) : ℝ := if Core z ∧ tag z = i then 1 else 0

lemma tri_score {n a b c z : ℂ} {i : Fin 6} (hn : ‖n‖ = 1)
    (ha : 2*U a z = Real.sqrt 3*U n z - V n z)
    (hb : 2*U b z = Real.sqrt 3*U n z + V n z)
    (hc : U c z = V n z)
    (ht : U a z ∈ Set.Icc 0.75 0.992 → U b z ∈ Set.Icc 0.75 0.992 →
      U c z ∈ Set.Icc (-0.205) 0.205 →
      (∀ m, Axis m → U m z ≤ 0.992) ∧ tag z = i) :
    tri n z ≤ score z i := by
  unfold tri
  by_cases h : (U n z,V n z) ∈ triSet
  · change U n z ∈ Set.Icc 1.027 1.145 ∧ |V n z| ≤ 1.73 * (1.145-U n z) at h
    obtain ⟨⟨h₁,h₂⟩,hv⟩ := h
    obtain ⟨h₃,h₄⟩ := abs_le.mp hv
    have h₅ : 1.73 * U n z ≤ Real.sqrt 3 * U n z :=
      mul_le_mul_of_nonneg_right (by nlinarith [rt,Real.sqrt_nonneg 3]) (by linarith)
    have h₆ : Real.sqrt 3 * U n z ≤ 1.7321 * U n z :=
      mul_le_mul_of_nonneg_right (by nlinarith [rt]) (by linarith)
    have h₇ : U c z ∈ Set.Icc (-0.205) 0.205 := by constructor <;> linarith
    obtain ⟨hp,hi⟩ := ht (by constructor <;> linarith) (by constructor <;> linarith) h₇
    have hcore : Core z := by
      refine ⟨by nlinarith [uv hn z,sq_nonneg (V n z),norm_nonneg z],?_,hp⟩
      have hy : (V n z)^2 ≤ 0.205^2 := by nlinarith [h₇.1,h₇.2]
      nlinarith [uv hn z]
    simp [score,hcore,hi,Set.indicator_apply]
    split <;> norm_num
  · rw [Set.indicator_of_notMem h]
    unfold score; split <;> norm_num

def vertices (z : ℂ) : ℝ :=
  tri D z + tri E z + tri F z + tri (-D) z + tri (-E) z + tri (-F) z

lemma vertices_mass : Mass vertices 0.14453112 := by
  have h := (((((tri_mass uD).add (tri_mass uE)).add (tri_mass uF)).add
    (tri_mass (n := -D) (by simp [uD]))).add (tri_mass (n := -E) (by simp [uE]))).add
    (tri_mass (n := -F) (by simp [uF]))
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 1200000 in
theorem vertices_bound (z : ℂ) : vertices z ≤ if Core z then 1 else 0 := by
  have h0 : tri D z ≤ score z 0 := by
    apply tri_score uD (a := A) (b := B) (c := C)
    · simp only [U,V,A,D]; ring_nf; rw [rt]; ring
    · simp only [U,V,B,D]; ring_nf; rw [rt]; ring
    · simp only [U,V,C,D]; ring
    · intro ha hb hc
      simp only [Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have h1 : tri E z ≤ score z 1 := by
    apply tri_score uE (a := B) (b := C) (c := (-A))
    · simp only [U,V,B,E]; ring
    · simp only [U,V,C,E]; ring
    · simp only [U,V,A,E,Complex.neg_re,Complex.neg_im]; ring
    · intro ha hb hc
      simp only [uneg,Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have h2 : tri F z ≤ score z 2 := by
    apply tri_score uF (a := C) (b := (-A)) (c := (-B))
    · simp only [U,V,C,F]; ring_nf; rw [rt]; ring
    · simp only [U,V,A,F,Complex.neg_re,Complex.neg_im]; ring_nf; rw [rt]; ring
    · simp only [U,V,B,F,Complex.neg_re,Complex.neg_im]; ring
    · intro ha hb hc
      simp only [uneg,Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have h3 : tri (-D) z ≤ score z 3 := by
    apply tri_score (by rw [norm_neg,uD]) (a := (-A)) (b := (-B)) (c := (-C))
    · simp only [U,V,A,D,Complex.neg_re,Complex.neg_im]; ring_nf; rw [rt]; ring
    · simp only [U,V,B,D,Complex.neg_re,Complex.neg_im]; ring_nf; rw [rt]; ring
    · simp only [U,V,C,D,Complex.neg_re,Complex.neg_im]; ring
    · intro ha hb hc
      simp only [uneg,Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have h4 : tri (-E) z ≤ score z 4 := by
    apply tri_score (by rw [norm_neg,uE]) (a := (-B)) (b := (-C)) (c := A)
    · simp only [U,V,B,E,Complex.neg_re,Complex.neg_im]; ring
    · simp only [U,V,C,E,Complex.neg_re,Complex.neg_im]; ring
    · simp only [U,V,A,E,Complex.neg_re,Complex.neg_im]; ring
    · intro ha hb hc
      simp only [uneg,Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have h5 : tri (-F) z ≤ score z 5 := by
    apply tri_score (by rw [norm_neg,uF]) (a := (-C)) (b := A) (c := B)
    · simp only [U,V,C,F,Complex.neg_re,Complex.neg_im]; ring_nf; rw [rt]; ring
    · simp only [U,V,A,F,Complex.neg_re,Complex.neg_im]; ring_nf; rw [rt]; ring
    · simp only [U,V,B,F,Complex.neg_re,Complex.neg_im]; ring
    · intro ha hb hc
      simp only [uneg,Set.mem_Icc] at ha hb hc
      constructor
      · intro n hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> (try simp only [uneg]) <;> linarith
      · unfold tag
        split_ifs <;> first | rfl | linarith
  have he : score z 0 + score z 1 + score z 2 + score z 3 + score z 4 + score z 5 =
      if Core z then 1 else 0 := by
    by_cases h : Core z
    · unfold score
      generalize tag z = i
      fin_cases i <;> norm_num [h, Fin.ext_iff]
    · simp [score,h]
  unfold vertices
  rw [← he]
  linarith

end Inaba13.Short
