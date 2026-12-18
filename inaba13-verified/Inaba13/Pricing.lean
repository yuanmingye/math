import Inaba13.Blend

/-! Pricing a complete interval. No floating-point elementary function
is evaluated by the checker. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area
open MeasureTheory
set_option maxHeartbeats 1200000

variable {c : ℂ} {e p q : ℝ} {a b m n : ℕ}

lemma cap_continuous : Continuous Area.cap :=
  continuous_const.min (continuous_const.mul g_cont)

lemma cap_integral (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in val a..val b, Area.cap t) ≤
      (val b-val a)*min 1 (79/75*sc (up a b)) := by
  have hi := (pair hab hb).ord
  have hc := cap_continuous.intervalIntegrable (val a) (val b) (μ := volume)
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hi)]
  apply le_min
  · rw [← smul_eq_mul,← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hi hc intervalIntegrable_const
      (fun _ _ => min_le_left _ _)
  · apply (intervalIntegral.integral_mono_on hi hc
      ((g_cont.intervalIntegrable _ _).const_mul (79/75))
      (fun _ _ => min_le_right _ _)).trans
    rw [intervalIntegral.integral_const_mul]
    linarith only [avg_upper hab hb]

lemma basic_at (c : ℂ) (e : ℝ) {t} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    slice A c e t ≤ 1/2+6*(Area.cap t-g t) := by
  have hk : Cut A c e t (Area.cap t) (g t) :=
    ⟨le_rfl,g_le t,Or.inl rfl,fun _ _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  refine (hk.slice_le (Or.inl rfl) ht).trans ?_
  unfold price
  rw [min_eq_right (g_cap t)]
  linarith

lemma cheap (c : ℂ) (e : ℝ) {t} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    slice A c e t ≤ 7 := by
  have h : Area.cap t ≤ 1 := min_le_left ..
  linarith [basic_at c e ht,g_pos t]

lemma integrate {w : ℝ → ℝ} {l r f : ℝ}
    (h : Cone.Interval l r) (hw : IntervalIntegrable w volume l r)
    (hh : ∀ t ∈ Set.Icc l r, slice A c e t ≤ 1/2+f*(Area.cap t-w t)) :
    (∫ t in l..r, slice A c e t) ≤
      (r-l)/2+f*((∫ t in l..r, Area.cap t)-(∫ t in l..r, w t)) := by
  have hc := cap_continuous.intervalIntegrable l r (μ := volume)
  have hi := (hc.sub hw).const_mul f
  apply (intervalIntegral.integral_mono_on h.ord (slice_between A c e h.left h.ord h.right)
    (IntervalIntegrable.add intervalIntegrable_const hi) hh).trans
  erw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hc hw]
  exact le_of_eq (by ring)

lemma basic_rate (a b : ℕ) :
    1/2 + min (6*(1-sc (down a b))) (8/25*sc (up a b)) ≤ rate (basic a b) := by
  have hs := sPos
  simp only [basic,rate,sc,small_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_min]
  have h := sub_nat (900*S) (900*down a b)
  push_cast at h ⊢
  rw [le_div_iff₀ (by positivity),add_mul,
    min_mul_of_nonneg _ _ (by positivity)]
  apply add_le_add
  · linarith
  · apply min_le_min
    · apply le_trans _ h
      field_simp
      linarith
    · field_simp; linarith

lemma paid_basic (c : ℂ) (e : ℝ) (hab : a ≤ b) (hb : b ≤ T) :
    Cone.Paid c e (val a) (val b) (rate (basic a b)) := by
  have h := pair hab hb
  have hl := sub_nonneg.mpr h.ord
  have k := integrate h (g_cont.intervalIntegrable _ _)
    (fun t ht => basic_at c e (h.mem ht))
  have hu := cap_integral hab hb
  have hd := avg_lower hab hb
  rw [mul_min_of_nonneg _ _ hl] at hu
  have h₂ : (∫ t in val a..val b, Area.cap t) ≤ 79/75 * (∫ t in val a..val b, g t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h.ord
      (cap_continuous.intervalIntegrable _ _) ((g_cont.intervalIntegrable _ _).const_mul _)
      (fun _ _ => min_le_right _ _)
  refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (basic_rate a b) hl))
  rw [mul_add,mul_min_of_nonneg _ _ hl,← min_add_add_left]
  exact le_min (by linarith only [(le_min_iff.mp hu).1,hd])
    (by linarith only [h₂,avg_upper hab hb])

def cutDown (m n : ℕ) := S*S*S/(m*n)

lemma inv_lower (hm : 1 ≤ sc m) (hn : 1 ≤ sc n) :
    sc (cutDown m n) ≤ 1/(sc m*sc n) := by
  have hs := sPos
  unfold sc at *
  have h₁ : (0:ℝ) < m := by rw [le_div_iff₀ hs] at hm; linarith
  have h₂ : (0:ℝ) < n := by rw [le_div_iff₀ hs] at hn; linarith
  apply (div_le_div_of_nonneg_right
    (floor_le (x := S*S*S) (y := m*n) (by push_cast; positivity)) hs.le).trans
  push_cast
  field_simp
  exact le_rfl

lemma rate_bound (a b m n r : ℕ) :
    1/2+(r:ℝ)/2*(min 1 (79/75*sc (up a b)) - sc (cutDown m n)) ≤
      rate (charge a b m n r) := by
  have hs := sPos
  simp only [charge,rate,small_eq,div_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (sub_nat _ _)
  rw [show S*S*S/(m*n) = cutDown m n from rfl]
  unfold sc
  push_cast
  rw [add_mul, mul_assoc ((r:ℝ)/2),sub_mul,min_mul_of_nonneg _ _ (by positivity)]
  have he : 79/75*((up a b:ℝ)/S)*(150*S) = 2*(79*(up a b:ℝ)) := by field_simp; ring
  rw [he,one_mul,show 150*(S:ℝ) = 2*(75*(S:ℝ)) by ring,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  exact le_of_eq (by ring)

lemma paid_roof {r : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    (ha : 1 ≤ affine p q (val a)) (hv : 1 ≤ affine p q (val b))
    (ea : affine p q (val a) = sc m) (eb : affine p q (val b) = sc n)
    (hh : ∀ t ∈ Set.Icc (val a) (val b),
        slice A c e t ≤ 1/2 + (r:ℝ)/2*(Area.cap t-((affine p q t)⁻¹)^2)) :
    Cone.Paid c e (val a) (val b) (rate (charge a b m n r)) := by
  have h := pair hab hb
  have hl := sub_nonneg.mpr h.ord
  have k := integrate h (recip_integrable h.ord ha hv) hh
  rw [recip_area h.ord ha hv,ea,eb] at k
  have hu := cap_integral hab hb
  have hd := mul_le_mul_of_nonneg_left
    (inv_lower (ha.trans_eq ea) (hv.trans_eq eb)) hl
  rw [← mul_div_assoc,mul_one] at hd
  refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (rate_bound a b m n r) hl))
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hu hd) (Nat.cast_nonneg (α := ℝ) r)]

lemma paid_affine {r : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    (ha : 1 ≤ affine p q (val a)) (hv : 1 ≤ affine p q (val b))
    (ea : affine p q (val a) = sc m) (eb : affine p q (val b) = sc n)
    (hg : (high a b m n = true ∧ r = 12) ∨ (low a b m n = true ∧ r = 1))
    (hcut : ∀ t ∈ Set.Icc (val a) (val b), Cut A c e t (Area.cap t)
      (max (g t) ((affine p q t)⁻¹^2))) :
    Cone.Paid c e (val a) (val b) (rate (charge a b m n r)) := by
  apply paid_roof hab hb ha hv ea eb
  intro t ht
  apply ((hcut t ht).slice_le (Or.inl rfl) ((pair hab hb).mem ht)).trans
  have hl := le_max_right (g t) ((affine p q t)⁻¹^2)
  unfold Area.price
  rcases hg with ⟨h,rfl⟩|⟨h,rfl⟩
  · have hk := high_ok (hab.trans hb) hb ha hv ea eb h ht
    have h₁ := affine_one ha hv ht
    have h₂ : ((affine p q t)⁻¹^2) ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith)) ((inv_le_one₀ (by linarith)).mpr h₁)
    have h₃ : ((affine p q t)⁻¹^2) ≤ min (Area.cap t) (max (g t) ((affine p q t)⁻¹^2)) :=
      le_min (le_min h₂ hk) hl
    push_cast
    linarith only [hl,h₃]
  · have hk := low_ok (hab.trans hb) hb ha hv ea eb h ht
    rw [min_eq_left (show Area.cap t ≤ max (g t) ((affine p q t)⁻¹^2) from
        (min_le_right ..).trans (hk.trans hl))]
    push_cast
    linarith only [hl]

end Inaba13.Fast
