import Inaba13.RadialIntegral

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

variable {n c : ℂ} {δ t x : ℝ}

lemma point_scale (n : ℂ) (t x : ℝ) :
    point n t x = (x:ℂ)*point n t 1 := by
  unfold point xy
  rw [mul_left_comm (x:ℂ)]
  congr 1
  apply Complex.ext <;> simp; ring

lemma at_start (hn : Axis n) (t : ℝ) :
    point n t (Real.sqrt (g t)) = unitPoint n t := by
  have hg := g_pos t
  have hs := point_sq hn.unit t 1
  have he : Real.sqrt (g t) * ‖point n t 1‖ = 1 := by
    have hq : (Real.sqrt (g t)*‖point n t 1‖)^2 = 1 := by
      rw [mul_pow,Real.sq_sqrt hg.le,mul_comm,hs,one_pow]
    nlinarith [show 0 ≤ Real.sqrt (g t)*‖point n t 1‖ by positivity]
  rw [point_scale,unitPoint,radial,eq_div_iff (Complex.ofReal_ne_zero.mpr (by
      intro hh; rw [hh,mul_zero] at he; norm_num at he)),mul_right_comm,← Complex.ofReal_mul,
      he,Complex.ofReal_one,one_mul]

def line (n w : ℂ) (t : ℝ) := 2*(U n w + V n w / Real.sqrt 3*t)

lemma distance_eq (n c : ℂ) (t x : ℝ) (k : ℤ × ℤ) :
    ‖point n t x+c-lat k‖^2 = ‖point n t x‖^2 + ‖lat k-c‖^2 - x*line n (lat k-c) t := by
  rw [ns,ns,ns]
  simp [point,xy,U,V,line]
  ring

lemma small_index {k : ℤ × ℤ} (hk : ‖lat k‖ ≤ 4) :
    k ∈ (Icc (-2:ℤ) 2) ×ˢ (Icc (-2:ℤ) 2) := by
  have he := chart_norm_sq k.1 k.2
  change ‖lat k‖^2 = _ at he
  have h₁ : 3*(k.1:ℝ)^2 ≤ 16 := by
    nlinarith [norm_nonneg (lat k),sq_nonneg ((k.1:ℝ)+2*k.2)]
  have h₂ : 3*(k.2:ℝ)^2 ≤ 16 := by
    nlinarith [norm_nonneg (lat k),sq_nonneg (2*(k.1:ℝ)+k.2)]
  have hi (a : ℤ) (ha : 3*(a:ℝ)^2 ≤ 16) : a ∈ Icc (-2:ℤ) 2 := by
    have hh : 3*a^2 ≤ 16 := by exact_mod_cast ha
    rw [mem_Icc]
    constructor <;> by_contra! hr <;> nlinarith
  exact mem_product.mpr ⟨hi _ h₁,hi _ h₂⟩

def copies (c : ℂ) :=
  (((Icc (-2:ℤ) 2) ×ˢ (Icc (-2:ℤ) 2))).filter (fun k => ‖lat k-c‖ ≤ 2.5)

lemma wedge_size {L : ℕ} {k} (hL : 0 < L) (hk : Fixed.Wedge L k) :
    ‖snap L k‖ ≤ 1.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hk
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hn : (0:ℝ) ≤ k.2 := by exact_mod_cast h₁
  have hs : 2*(k.1:ℝ)+k.2 ≤ L := by exact_mod_cast h₃
  have hg : (k.2:ℝ) ≤ k.1 := by exact_mod_cast h₂
  have hx : 2*((k.1:ℝ)/L) + k.2/L ≤ 1 := by field_simp; linarith
  have hy : (k.2:ℝ)/L ≤ 1/3 := by field_simp; linarith
  have ha : 0 ≤ (k.2:ℝ)/L := by positivity
  have hb : 0 ≤ (k.1:ℝ)/L := div_nonneg (hn.trans hg) hl.le
  unfold snap
  nlinarith [chart_norm_sq ((k.1:ℝ)/L) (k.2/L),
    show (2*((k.1:ℝ)/L)+k.2/L)^2 ≤ 1 by nlinarith]

lemma point_size (hn : Axis n) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : ‖point n t x‖^2 ≤ 4/3 := by
  nlinarith [point_sq hn.unit t x,hx.1,hx.2,
    mul_le_mul_of_nonneg_left (g_min ht) (sq_nonneg ‖point n t x‖)]

/-- Under a possible hit, the nearest copy must be amongst the 25 tested. -/
lemma possible_copy {z : ℂ} (hc : ‖c‖ ≤ 1.2) (hz : ‖z‖^2 ≤ 4/3) (hd : δ ≤ 1/20)
    {k} (hh : ‖z+c-lat k‖ ≤ ‖z‖ + δ) : k ∈ copies c := by
  have hw : ‖lat k-c‖ ≤ 2.5 := by
    have ht := norm_sub_le z (z+c-lat k)
    rw [show z-(z+c-lat k) = lat k-c by ring] at ht
    nlinarith
  have ht := norm_add_le (lat k-c) c
  rw [sub_add_cancel] at ht
  exact mem_filter.mpr ⟨small_index (by linarith),hw⟩

lemma no_hit (hn : Axis n) (ht : t ∈ Set.Icc (-1:ℝ) 1) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hc : ‖c‖ ≤ 1.2) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    (h : ∀ k ∈ copies c, x*line n (lat k-c) t ≤ ‖lat k-c‖^2-12/5*δ) :
    ‖point n t x‖ + δ < gap (point n t x+c) := by
  obtain ⟨k,hk⟩ := nearest (point n t x+c)
  rw [hk]
  by_contra! hh
  have hz := point_size hn ht hx
  have h₁ := h k (possible_copy hc hz hd hh)
  exact (radial_margin hδ hd (norm_nonneg _) hz
    (by linarith only [h₁,distance_eq n c t x k])).not_ge hh

/-- If the unit-radius test excludes this ray then no positive charge
is necessary. -/
lemma excluded (hn : Axis n) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    {k} (he : ‖lat k-c‖^2+2*δ ≤ Real.sqrt (g t)*line n (lat k-c) t) :
    Cut n c δ t (g t) (g t) := by
  refine ⟨le_rfl,g_le _,Or.inr ⟨rfl,rfl,?_⟩,fun _ _ hl hu => (hl.not_ge hu).elim⟩
  have hs := point_sq hn.unit t (Real.sqrt (g t))
  rw [Real.sq_sqrt (g_pos t).le] at hs
  have hz : ‖point n t (Real.sqrt (g t))‖^2 = 1 :=
    mul_right_cancel₀ (g_pos t).ne' (by rw [hs,one_mul])
  rw [← at_start hn]
  have hb := exclude_margin hδ hd (norm_nonneg (point n t (Real.sqrt (g t))+c-lat k))
    (by linarith only [distance_eq n c t (Real.sqrt (g t)) k,he,hz])
  linarith [gap_le (point n t (Real.sqrt (g t))+c) k]

/-- Given a dominating affine function M at t, the squared cutoff is M⁻².
Small denominators are handled without division, just as for the
restricted angular range in the integer algorithm. -/
lemma lower (hn : Axis n) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hc : ‖c‖ ≤ 1.2) (hδ : 0 < δ) (hd : δ ≤ 1/20)
    {M : ℝ} (hm : 1 ≤ M) (hv : ∀ k ∈ copies c,
      line n (lat k-c) t ≤ -4*δ ∨
      (0 ≤ ‖lat k-c‖^2-12/5*δ ∧ line n (lat k-c) t ≤ M*(‖lat k-c‖^2-12/5*δ))) :
    Cut n c δ t (cap t) (max (g t) ((M⁻¹)^2)) := by
  have hp : 0 < M := by linarith
  have hi : 0 < M⁻¹ := by positivity
  have hu : M⁻¹ ≤ 1 := by rw [inv_le_one₀ hp]; exact hm
  refine ⟨le_max_left ..,max_le (g_le t) (pow_le_one₀ hi.le hu),Or.inl rfl,?_⟩
  intro x hx hl hb
  have h₁ : x^2 ≤ M⁻¹^2 := (le_max_iff.mp hb).resolve_left hl.not_ge
  have h₂ : x ≤ M⁻¹ := by nlinarith
  have h₃ : x*M ≤ 1 := by rwa [← le_div_iff₀ hp,one_div]
  apply no_hit hn ht hx hc hδ hd
  intro k hk
  rcases hv k hk with he|⟨h₄,he⟩
  · have h₄ : 0.6 ≤ x := by nlinarith [g_min ht,hx.1]
    nlinarith only [mul_le_mul_of_nonneg_left he hx.1.le,
      mul_le_mul_of_nonneg_right h₄ hδ.le,sq_nonneg ‖lat k-c‖]
  · exact (mul_le_mul_of_nonneg_left he hx.1.le).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left h₄ h₃)

end Inaba13.Area
