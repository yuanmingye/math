import Inaba13.Planar

/-!
We require the projected point to remain strictly farthest throughout
an inward move. For a fixed relative centre,
 the risky directions lie in two very short arcs.
-/
noncomputable section
namespace Inaba13.Joint
open MeasureTheory Short
open scoped Classical
set_option maxHeartbeats 1500000

def rho : ℝ := 0.9999999

lemma rho_pos : 0 < rho := by norm_num [rho]
lemma rho_lt : rho < 1 := by norm_num [rho]

def Risk (w e : ℂ) : Prop := ‖e‖ = 1 ∧ ‖e-w‖ < 1 ∧ rho ≤ ‖(rho:ℂ)*e-w‖

variable {w e f z : ℂ}

lemma radial_unit (hz : 0 < ‖z‖) : ‖radial z‖ = 1 := by
  unfold radial
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hz.le,div_self hz.ne']

lemma radial_mul (hz : 0 < ‖z‖) : (‖z‖:ℂ)*radial z = z := by
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')

lemma Risk.away (h : Risk w e) : 0 < ‖w‖ := by
  apply norm_pos_iff.mpr
  intro h₀
  have hu := h.2.1
  rw [h₀,sub_zero,h.1] at hu
  exact lt_irrefl _ hu

lemma Risk.axis (h : Risk w e) (r : ℝ) :
    ‖(r:ℂ)*e-w‖^2 = r^2+‖w‖^2-2*r*‖w‖*U (radial w) e := by
  have hs : ‖(r:ℂ)*e-w‖^2 = r^2*‖e‖^2+‖w‖^2-2*r*U w e := by
    rw [ns,ns,ns]
    simp [U]
    ring
  have hu : U w e = ‖w‖*U (radial w) e := by
    conv_lhs => rw [← radial_mul h.away]
    simp [U]
    ring
  rw [hs,h.1,hu]
  ring

lemma Risk.range (h : Risk w e) :
    ‖w‖/2 < U (radial w) e ∧ rho*U (radial w) e ≤ ‖w‖/2 := by
  have h₁ : ‖e-w‖^2 < 1 := by nlinarith [h.2.1,norm_nonneg (e-w)]
  have h₂ := pow_le_pow_left₀ rho_pos.le h.2.2 2
  rw [h.axis] at h₂
  have h₃ := h.axis 1
  rw [Complex.ofReal_one, one_mul] at h₃
  constructor
  · apply (mul_lt_mul_iff_of_pos_left h.away).mp
    linarith only [h₁,h₃]
  · apply (mul_le_mul_iff_of_pos_left h.away).mp
    linarith only [h₂]

lemma Risk.adjacent (he : Risk w e) (hf : Risk w f) :
    U (radial w) e - U (radial w) f ≤ 0.0000001 := by
  have hh := he.range.2.trans hf.range.1.le
  have hu := (le_abs_self _).trans (uv_le (radial_unit he.away) e).1
  unfold rho at hh
  linarith only [hh,hu,he.1]

/-- When the relative centre stays away from tangency, one gains a linear
rather than square-root bound in the radial displacement. -/
def span (w : ℂ) : ℝ := if ‖w‖ ≤ 1.75 then 0.0000005 else 0.000448

lemma span_le (w : ℂ) : span w ≤ 0.000448 := by unfold span; split <;> norm_num
lemma span_nn (w : ℂ) : 0 ≤ span w := by unfold span; split <;> norm_num

lemma Risk.close (he : Risk w e) (hf : Risk w f)
    (hs : 0 ≤ V (radial w) e * V (radial w) f) : ‖e-f‖ ≤ span w := by
  let n := radial w
  have hn : ‖n‖ = 1 := radial_unit (by linarith [he.away])
  have hu : |U n e - U n f| ≤ 0.0000001 :=
    abs_le.mpr ⟨by linarith only [show U n f - U n e ≤ 0.0000001 from hf.adjacent he],
      he.adjacent hf⟩
  have hu' : |U n e + U n f| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [(uv_le hn e).1,(uv_le hn f).1,he.1,hf.1])
  have ht : |U n e ^ 2 - U n f ^ 2| ≤ 0.0000002 := by
    rw [sq_sub_sq,abs_mul]
    nlinarith [abs_nonneg (U n e - U n f)]
  have he' := uv hn e
  have hf' := uv hn f
  rw [he.1] at he'
  rw [hf.1] at hf'
  have hv : (V n e - V n f)^2 ≤ 0.0000002 := by
    have hh : (V n e - V n f)^2 ≤ |V n e ^ 2 - V n f ^ 2| := by
      have ha : |V n e - V n f| ≤ |V n e + V n f| := by
        change 0 ≤ V n e * V n f at hs
        nlinarith [sq_abs (V n e-V n f),sq_abs (V n e+V n f),abs_nonneg (V n e+V n f)]
      rw [sq_sub_sq,abs_mul]
      nlinarith [sq_abs (V n e-V n f),abs_nonneg (V n e-V n f)]
    rw [show V n e ^ 2 - V n f ^ 2 = -(U n e ^ 2 - U n f ^ 2) by linarith,abs_neg] at hh
    exact hh.trans ht
  have hn' := uv hn (e-f)
  rw [show U n (e-f) = U n e-U n f by simp [U]; ring,
      show V n (e-f) = V n e-V n f by simp [V]; ring] at hn'
  unfold span
  split
  · next hw =>
      have hlow (t : ℂ) (ht : Risk w t) : 0.45^2 ≤ V n t^2 := by
        have hu₁ : 0 < U n t := lt_trans (by linarith [ht.away] : 0 < ‖w‖ / 2) ht.range.1
        have hu₂ : rho * U n t ≤ ‖w‖ / 2 := ht.range.2
        unfold rho at hu₂
        have hu₃ : U n t ≤ 0.88 := by linarith
        have hd := uv hn t
        rw [ht.1] at hd
        nlinarith only [hu₁,hu₃,hd]
      have hbig : 0.6 ≤ |V n e + V n f| := by
        change 0 ≤ V n e * V n f at hs
        nlinarith only [hlow e he,hlow f hf,hs,abs_nonneg (V n e+V n f),sq_abs (V n e+V n f)]
      have hsm : |V n e - V n f| ≤ 0.00000034 := by
        rw [show U n e^2-U n f^2 = -(V n e^2-V n f^2) by linarith,abs_neg,sq_sub_sq,abs_mul] at ht
        nlinarith only [ht,hbig,abs_nonneg (V n e-V n f)]
      nlinarith only [hn',hu,hsm,sq_abs (U n e-U n f),abs_nonneg (U n e-U n f),
        sq_abs (V n e-V n f),abs_nonneg (V n e-V n f)]
  · nlinarith only [hn',hu,hv,sq_abs (U n e-U n f),abs_nonneg (U n e-U n f)]

/-- A common interval for the transverse component on one short arc. -/
lemma enclosure {S : Set ℝ} (h₀ : 0 ∈ S) {d : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x-y ≤ d) :
    ∃ b : ℝ, b ≤ 0 ∧ 0 ≤ b+d ∧ ∀ x ∈ S, b ≤ x ∧ x ≤ b+d := by
  have hb : BddBelow S := ⟨-d,fun x hx => by linarith [h 0 h₀ x hx]⟩
  have hu (x : ℝ) (hx : x ∈ S) : x ≤ sInf S + d := by
    have ht : x-d ≤ sInf S := le_csInf ⟨_,h₀⟩ (fun y hy => by linarith [h x hx y hy])
    linarith
  exact ⟨sInf S,csInf_le hb h₀,hu 0 h₀,fun x hx => ⟨csInf_le hb hx,hu x hx⟩⟩

def thin (f : ℂ) (b d : ℝ) := box f 0.9999 1.027 (1.027*b) (1.027*(b+d))

lemma thin_mass (hf : ‖f‖ = 1) (b d : ℝ) (hd : 0 ≤ d) :
    Mass (thin f b d) (0.0271*1.027*d) := by
  convert box_mass hf (show (0.9999:ℝ) ≤ 1.027 by norm_num)
    (show 1.027*b ≤ 1.027*(b+d) by linarith) using 1
  ring

lemma thin_one (hf : ‖f‖ = 1) (hz : 1 ≤ ‖z‖) (hz' : ‖z‖ < 1.027)
    (h : ‖radial z-f‖ ≤ 0.000448)
    {b d : ℝ} (h₁ : b ≤ 0) (h₂ : 0 ≤ b+d)
    (h₃ : b ≤ V f (radial z) ∧ V f (radial z) ≤ b+d) : thin f b d z = 1 := by
  have he : ‖radial z‖ = 1 := radial_unit (by linarith)
  have ht : 0.9999 ≤ U f (radial z) := by
    have hs : ‖radial z-f‖^2 = ‖radial z‖^2+‖f‖^2-2*U f (radial z) := by
      rw [ns,ns,ns]
      simp [U]
      ring
    rw [he,hf] at hs
    nlinarith [norm_nonneg (radial z-f)]
  have hu : U f z = ‖z‖ * U f (radial z) := by
    conv_lhs => rw [← radial_mul (z := z) (by linarith)]
    simp [U]; ring
  have hv : V f z = ‖z‖ * V f (radial z) := by
    conv_lhs => rw [← radial_mul (z := z) (by linarith)]
    simp [V]; ring
  unfold thin box
  apply if_pos
  have hl := mul_le_mul_of_nonneg_left h₃.1 (norm_nonneg z)
  have hh := mul_le_mul_of_nonneg_left h₃.2 (norm_nonneg z)
  refine ⟨⟨by rw [hu]; nlinarith, by linarith [(le_abs_self _).trans (uv_le hf z).1]⟩,
    by rw [hv]; constructor <;> nlinarith⟩

/-- An interval of width equal to the diameter suffices. Placing boxes
symmetrically about an arbitrary centre would double this width. -/
theorem guard (w : ℂ) : ∃ g : ℂ → ℝ, Mass g (2*0.0271*1.027*span w) ∧ (∀ z, 0 ≤ g z) ∧
    ∀ z, 1 ≤ ‖z‖ → ‖z‖ < 1.027 → Risk w (radial z) → 1 ≤ g z := by
  have one (P : ℂ → Prop)
      (hs : ∀ e f, P e → P f → 0 ≤ V (radial w) e * V (radial w) f) :
      ∃ f b, ‖f‖ = 1 ∧ ∀ z, 1 ≤ ‖z‖ → ‖z‖ < 1.027 → Risk w (radial z) →
        P (radial z) → thin f b (span w) z = 1 := by
    by_cases h : ∃ e, Risk w e ∧ P e
    · obtain ⟨e,he,hp⟩ := h
      let S := {x : ℝ | ∃ t, Risk w t ∧ P t ∧ x = V e t}
      have h₀ : 0 ∈ S := ⟨e,he,hp,by simp [V]; ring⟩
      have hd : ∀ x ∈ S, ∀ y ∈ S, x-y ≤ span w := by
        rintro _ ⟨u,hu,hu',rfl⟩ _ ⟨v,hv,hv',rfl⟩
        rw [show V e u - V e v = V e (u-v) by simp [V]; ring]
        exact (le_abs_self _).trans ((uv_le he.1 _).2.trans (hu.close hv (hs _ _ hu' hv')))
      obtain ⟨b,h₁,h₂,h₃⟩ := enclosure h₀ hd
      exact ⟨e,b,he.1,fun z hl hu hr hq => thin_one he.1 hl hu
        ((hr.close he (hs _ _ hq hp)).trans (span_le w)) h₁ h₂ (h₃ _ ⟨_,hr,hq,rfl⟩)⟩
    · exact ⟨1,0,norm_one,fun z _ _ hr hp => (h ⟨_,hr,hp⟩).elim⟩
  obtain ⟨f,b,hf,hf'⟩ := one (fun e => 0 ≤ V (radial w) e)
    (fun _ _ h h' => mul_nonneg h h')
  obtain ⟨g,c,hg,hg'⟩ := one (fun e => V (radial w) e ≤ 0)
    (fun _ _ h h' => mul_nonneg_of_nonpos_of_nonpos h h')
  have hn (e b z) : 0 ≤ thin e b (span w) z := box_nn ..
  refine ⟨fun z => thin f b (span w) z + thin g c (span w) z,
    ?_, fun z => add_nonneg (hn _ _ _) (hn _ _ _), ?_⟩
  · convert (thin_mass hf b _ (span_nn w)).add (thin_mass hg c _ (span_nn w)) using 1
    ring
  · intro z hl hu hr
    change 1 ≤ thin f b (span w) z + thin g c (span w) z
    rcases le_total 0 (V (radial w) (radial z)) with hp|hp
    · rw [hf' z hl hu hr hp]
      exact le_add_of_nonneg_right (hn _ _ _)
    · rw [hg' z hl hu hr hp]
      exact le_add_of_nonneg_left (hn _ _ _)

end Inaba13.Joint
