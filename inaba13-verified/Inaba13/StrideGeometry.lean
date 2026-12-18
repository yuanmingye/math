import Inaba13.Lookup

noncomputable section
namespace Inaba13.Stride
open Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000


/-- A block of n consecutive annuli, each of width (2*u+1)/L.
The circle is divided into 24*K angles irrespective of the radial step. -/
structure Block where
  L : ℕ
  p : ℕ
  n : ℕ
  u : ℕ
  K : ℕ
  d : ℕ
  target : ℕ


namespace Block

def step (v : Block) := 2*v.u+1
def stop (v : Block) := v.p+v.step*v.n
def index (v : Block) (i : ℕ) := v.p+v.step*i+v.u
def width (v : Block) := (v.d:ℝ)/(128*v.L)
def tol (v : Block) := ((v.d:ℝ)+223)/(128*v.L)

def Fit (v : Block) : Prop :=
  0 < v.L ∧ 0 < v.K ∧ 0 < v.n ∧ v.stop ≤ 100000 ∧
  (64*v.step*v.K)^2 + (17*v.stop)^2 ≤ (v.d*v.K)^2
instance (v : Block) : Decidable v.Fit := by unfold Fit; infer_instance

variable {v : Block} {r t : ℝ} {i k : ℕ}

lemma index_lt (hi : i < v.n) : v.index i < v.stop := by
  have h := Nat.mul_le_mul_left v.step hi
  rw [Nat.mul_succ] at h
  unfold index stop step at *
  omega

def Band (v : Block) (i : ℕ) (r : ℝ) : Prop :=
  ((v.p:ℝ)+v.step*i)/v.L ≤ r ∧ r ≤ ((v.p:ℝ)+v.step*((i:ℝ)+1))/v.L

lemma choose (hv : v.Fit) (hr : (v.p:ℝ)/v.L ≤ r) (hu : r ≤ (v.stop:ℝ)/v.L) :
    ∃ i < v.n, v.Band i r := by
  have hl : (0:ℝ) < v.L := by exact_mod_cast hv.1
  have hs : (0:ℝ) < v.step := by unfold step; positivity
  rw [div_le_iff₀ hl] at hr
  rw [le_div_iff₀ hl] at hu
  let x := (r*v.L-v.p)/v.step
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hs.le
  have hn := hv.2.2.1
  refine ⟨min ⌊x⌋₊ (v.n-1),by omega,?_⟩
  unfold Band
  rw [div_le_iff₀ hl,le_div_iff₀ hl]
  have h₁ : (↑(min ⌊x⌋₊ (v.n-1)):ℝ) ≤ x :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hx)
  rw [show x = (r*v.L-v.p)/v.step from rfl,le_div_iff₀ hs] at h₁
  constructor
  · linarith
  rcases min_choice ⌊x⌋₊ (v.n-1) with h|h
  · rw [h]
    have h₂ := Nat.lt_floor_add_one x
    unfold x at h₂
    rw [div_lt_iff₀ hs] at h₂
    linarith
  · rw [h,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    unfold stop at hu
    push_cast at hu
    exact hu

lemma chord (r m t s : ℝ) (hr : 0 ≤ r) (hm : 0 ≤ m) :
    ‖rot t*(r:ℂ)-rot s*(m:ℂ)‖^2 ≤ (r-m)^2 + r*m*(2*Real.pi*(t-s))^2 := by
  have he : rot t*(r:ℂ)-rot s*(m:ℂ) = rot s*(rot (t-s)*(r:ℂ)-(m:ℂ)) := by
    rw [mul_sub,← mul_assoc,← rot_add,add_sub_cancel]
  rw [he,norm_mul,rot_norm,one_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,rot_norm,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr,Real.norm_of_nonneg hm]
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,rot,Complex.exp_ofReal_mul_I_re]
  linarith only [mul_le_mul_of_nonneg_right
    (Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(t-s))) (mul_nonneg hr hm)]

lemma angle (hv : v.Fit) (ht : t ∈ Set.Icc (tick v.K k) (tick v.K (k+1))) :
    |2*Real.pi*(t - mid v.K k)| ≤ 17/(128*(v.K:ℝ)) := by
  have hp : 0 < (v.K:ℝ) := by exact_mod_cast hv.2.1
  have h : |t - mid v.K k| ≤ 1/(48*(v.K:ℝ)) := by
    rcases ht with ⟨ht1,ht2⟩
    unfold tick at ht1 ht2
    push_cast at ht2
    unfold mid
    apply abs_le.mpr
    constructor <;> field_simp at ht1 ht2 ⊢ <;> linarith
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi))
  field_simp
  linarith [Real.pi_lt_d20]

lemma displacement (hv : v.Fit) (hi : i < v.n) (hb : v.Band i r)
    (ht : t ∈ Set.Icc (tick v.K k) (tick v.K (k+1))) :
    ‖rot t*(r:ℂ)-polarMid v.L v.K (v.index i) k‖ ≤ v.width := by
  have hl : (0:ℝ) < v.L := by exact_mod_cast hv.1
  have hp : (0:ℝ) < v.K := by exact_mod_cast hv.2.1
  let m := ((v.index i:ℝ)+1/2)/v.L
  have h₁ := hb.1
  have h₂ := hb.2
  have hr : 0 ≤ r := le_trans (by positivity) h₁
  have hm : 0 ≤ m := by unfold m; positivity
  have hu : r ≤ (v.stop:ℝ)/v.L := by
    apply h₂.trans
    unfold stop
    push_cast
    have hik : (i:ℝ)+1 ≤ v.n := by exact_mod_cast hi
    gcongr
  have hq : m ≤ (v.stop:ℝ)/v.L := by
    have hik : (v.index i:ℝ)+1 ≤ v.stop := by exact_mod_cast index_lt hi
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have ha : |r-m| ≤ (v.step:ℝ)/(2*v.L) := by
    unfold m index step
    unfold step at h₁ h₂
    push_cast at h₁ h₂ ⊢
    apply abs_le.mpr
    constructor <;> field_simp at h₁ h₂ ⊢ <;> linarith
  have hf : (64*(v.step:ℝ)*v.K)^2+(17*(v.stop:ℝ))^2 ≤ ((v.d:ℝ)*v.K)^2 := by
    exact_mod_cast hv.2.2.2.2
  have hw : (v.step/(2*(v.L:ℝ)))^2 + ((v.stop:ℝ)/v.L)*((v.stop:ℝ)/v.L)*
      (17/(128*(v.K:ℝ)))^2 ≤ v.width^2 := by
    unfold width
    field_simp
    linarith only [hf]
  apply le_of_sq_le_sq _ (by unfold width; positivity)
  apply (chord r m t (mid v.K k) hr hm).trans
  apply le_trans _ hw
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have ht' := pow_le_pow_left₀ (abs_nonneg _) (angle hv ht) 2
  rw [sq_abs] at ha' ht'
  exact add_le_add ha' (mul_le_mul (mul_le_mul hu hq hm (by positivity)) ht'
    (sq_nonneg _) (by positivity))

end Block
end Inaba13.Stride
