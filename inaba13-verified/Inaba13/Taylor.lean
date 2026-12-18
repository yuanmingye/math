import Inaba13.Sector
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/- The 18th order exponential used for fixed-point ray directions.
All divisions on integers below are Euclidean divisions. -/
def scale : ℤ := 1000000000000000
def turnScale : ℤ := 4294967296
def piInt : ℤ := 3141592653589793
def invRoot : ℤ := 577350269189625
def theta (Q i : ℕ) := piInt * (2*(i:ℤ)+1) / (24*(Q:ℤ))
def term (x : ℤ) (n : ℕ) : ℤ :=
  n.fold (fun m _ u => u*x/(scale*((m:ℤ)+1))) scale

def spin (n : ℕ) : ℤ × ℤ :=
  n.fold (fun _ _ u => (-u.2,u.1)) (1,0)

lemma term_succ (x : ℤ) (n : ℕ) :
    term x (n+1) = term x n * x / (scale*((n:ℤ)+1)) := by
  unfold term; rw [Nat.fold_succ]

lemma spin_succ (n : ℕ) : spin (n+1) = (-(spin n).2,(spin n).1) := by
  unfold spin; rw [Nat.fold_succ]

def co (x : ℤ) := ∑ m ∈ range 19, term x m * (spin m).1
def si (x : ℤ) := ∑ m ∈ range 19, term x m * (spin m).2

lemma int_div (a : ℤ) {b : ℤ} (h : 0 < b) :
    ((a/b:ℤ):ℝ) * b ≤ a ∧ (a:ℝ) < (((a/b:ℤ):ℝ)+1)*b := by
  exact ⟨by exact_mod_cast Int.ediv_mul_le a h.ne',
         by exact_mod_cast Int.lt_ediv_add_one_mul_self a h⟩

lemma int_err (a : ℤ) {b : ℤ} (h : 0 < b) :
    |(a:ℝ)/b - ((a/b:ℤ):ℝ)| ≤ 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := int_div a h
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hb,div_le_iff₀ hb]
  constructor <;> linarith

lemma theta_error {Q i : ℕ} (hi : i < 2*Q) :
    |2*Real.pi*mid Q i - (theta Q i:ℝ)/scale| ≤ 2/1000000000000000 := by
  have hp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hu : 2*(i:ℝ)+1 ≤ 4*Q := by exact_mod_cast (show 2*i+1 ≤ 4*Q by omega)
  have hl : (0:ℝ) ≤ 2*i+1 := by positivity
  have he := int_div (piInt*(2*(i:ℤ)+1)) (show (0:ℤ) < 24*Q by omega)
  unfold theta mid scale
  unfold piInt at *
  push_cast at he ⊢
  have h₁ := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hl
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hl
  rw [abs_le]
  constructor <;> field_simp <;> linarith [he.1,he.2]

def arg (x : ℤ) : ℂ := (((x:ℝ)/scale:ℝ):ℂ) * Complex.I

lemma arg_close {Q i : ℕ} (hi : i < 2*Q) :
    ‖arg (theta Q i)‖ ≤ 1 ∧
    ‖rot (mid Q i) - Complex.exp (arg (theta Q i))‖ ≤ 4/1000000000000000 := by
  have hh : 2*Real.pi*mid Q i ≤ 0.6 := by
    have hp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hu : (i:ℝ) + 1 ≤ 2*Q := by exact_mod_cast hi
    have ht : 0 ≤ (i:ℝ)+1/2 := by positivity
    unfold mid; field_simp
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le ht]
  have h₀ : 0 ≤ 2*Real.pi*mid Q i := by unfold mid; positivity
  let z := arg (theta Q i)
  let v := ((2*Real.pi*mid Q i:ℝ):ℂ)*Complex.I
  have hd : ‖v-z‖ ≤ 2/1000000000000000 := by
    unfold v z arg
    rw [← sub_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
    exact theta_error hi
  constructor
  · unfold arg
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (theta_error hi)
    constructor <;> linarith
  · have h₁ := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖v-z‖ ≤ 1)
    have h₂ := norm_add_le (Complex.exp (v-z)-1-(v-z)) (v-z)
    rw [sub_add_cancel] at h₂
    have he : Complex.exp v - Complex.exp z = (Complex.exp (v-z)-1)*Complex.exp z := by
      rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
    change ‖Complex.exp v - Complex.exp z‖ ≤ _
    rw [he,norm_mul,show ‖Complex.exp z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    nlinarith only [h₁,h₂,hd,norm_nonneg (v-z)]

lemma term_bound {x : ℤ} (hx : ‖arg x‖ ≤ 1) (m : ℕ) :
    ‖(scale:ℂ) * (arg x ^ m / m.factorial) - (term x m:ℂ) * Complex.I^m‖ ≤ (m:ℝ) := by
  induction m with
  | zero => simp [term]
  | succ m ih =>
    let z := arg x / ((m:ℂ)+1)
    have hm : 1 ≤ (m:ℝ)+1 := by simp
    have hn : ‖z‖ ≤ 1 := by
      unfold z
      rw [norm_div,show (m:ℂ)+1 = (((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_of_nonneg (by linarith),div_le_iff₀ (by linarith)]
      linarith
    let u := (scale:ℂ)*(arg x ^ m / m.factorial)
    let v := (term x m:ℂ)*Complex.I^m
    have hr : ‖v*z - (term x (m+1):ℂ)*Complex.I^(m+1)‖ ≤ 1 := by
      let r := ((term x m*x:ℤ):ℝ)/((scale*((m:ℤ)+1):ℤ):ℝ) - (term x (m+1):ℝ)
      have he : |r| ≤ 1 := by
        unfold r
        rw [term_succ]
        exact int_err _ (by unfold scale; positivity)
      have he' : v*z - (term x (m+1):ℂ)*Complex.I^(m+1) = (r:ℂ)*Complex.I^(m+1) := by
        unfold v z arg r
        push_cast
        rw [pow_succ,div_mul_eq_div_div]; ring
      rw [he',norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_I,one_pow,mul_one]
      exact he
    have hu : (scale:ℂ)*(arg x ^ (m+1) / (m+1).factorial) = u*z := by
      unfold u z
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      rw [div_mul_eq_div_div]; ring
    rw [Nat.cast_succ,hu]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (v*z) _).trans
    rw [← sub_mul,norm_mul]
    exact add_le_add (by simpa using mul_le_mul ih hn (norm_nonneg _) (Nat.cast_nonneg m)) hr

lemma spin_eq (n : ℕ) : (spin n).1 + ((spin n).2:ℂ)*Complex.I = Complex.I^n := by
  induction n with
  | zero => simp [spin]
  | succ n ih =>
    rw [pow_succ,← ih,add_mul,mul_assoc,Complex.I_mul_I]
    simp only [spin_succ,Int.cast_neg]
    ring

def poly (x : ℤ) : ℂ := (co x:ℂ) + (si x:ℂ)*Complex.I

lemma poly_eq (x : ℤ) : poly x = ∑ m ∈ range 19, (term x m:ℂ)*Complex.I^m := by
  unfold poly co si
  push_cast
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [← spin_eq]; ring

lemma scale_norm : ‖(scale:ℂ)‖ = 1000000000000000 := by norm_num [scale]

lemma series_bound {x : ℤ} (hx : ‖arg x‖ ≤ 1) :
    ‖(scale:ℂ)*Complex.exp (arg x) - poly x‖ ≤ 172 := by
  let p := ∑ m ∈ range 19, arg x ^ m / (m.factorial:ℂ)
  have ht : ‖(scale:ℂ)*Complex.exp (arg x) - (scale:ℂ)*p‖ ≤ 1 := by
    rw [← mul_sub,norm_mul,scale_norm]
    have he := Complex.exp_bound hx (by decide : 0 < 19)
    have hp : ‖arg x‖^19 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1000000000000000)).trans
    norm_num [Nat.factorial]
    linarith
  have hp : ‖(scale:ℂ)*p - poly x‖ ≤ 171 := by
    unfold p
    rw [poly_eq,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun m _ => term_bound hx m)).trans
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  linarith [norm_sub_le_norm_sub_add_norm_sub
    ((scale:ℂ)*Complex.exp (arg x)) ((scale:ℂ)*p) (poly x)]

lemma ray_bound {Q i : ℕ} (hi : i < 2*Q) :
    ‖(scale:ℂ)*rot (mid Q i) - poly (theta Q i)‖ ≤ 176 := by
  obtain ⟨ha,hb⟩ := arg_close hi
  have he := series_bound ha
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((scale:ℂ)*Complex.exp (arg (theta Q i))) _).trans
  rw [← mul_sub,norm_mul,scale_norm]
  linarith

end Inaba13.Fixed
