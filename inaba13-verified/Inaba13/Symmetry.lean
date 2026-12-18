import Inaba13.Envelope

noncomputable section
namespace Inaba13
open MeasureTheory Finset
open scoped Classical ComplexConjugate

lemma nearBlock_add (x c : ℂ) (δ : ℝ) (k) : nearBlock (x+lat k) c δ ↔ nearBlock x c δ := by
  unfold nearBlock
  rw [gap_add]
  constructor
  · rintro ⟨l,hl⟩
    use l-k
    rwa [show x-lat (l-k) = x+lat k-lat l by rw [lat_sub]; ring]
  · rintro ⟨l,hl⟩
    use l+k
    rwa [lat_add, add_sub_add_right_eq_sub]

lemma envelope_add (x c : ℂ) (δ : ℝ) (k) :
    envelope (x+lat k) c δ = envelope x c δ := by
  unfold envelope
  simp only [add_right_comm x (lat k) c, gap_add, nearBlock_add]

lemma envelope_shift (z c : ℂ) (δ : ℝ) :
    (∫ p, envelope (z+chart p.1 p.2) c δ ∂square) = envelopeMean c δ := by
  obtain ⟨r,s,rfl⟩ := chart_surj z
  have hi : Integrable (fun p => envelope (chart r s+chart p.1 p.2) c δ) square :=
    envelope_integrable_of_measurable (measurable_const.add chart_cont.measurable) _ _
  unfold envelopeMean
  rw [integral_prod _ hi,integral_prod _ (envelope_integrable c δ)]
  let f (a : ℝ) := ∫ b, envelope (chart a b) c δ ∂uniform
  have hf : Function.Periodic f 1 := by
    intro a
    have he (b : ℝ) : chart (a+1) b = chart a b + lat (1,0) := by
      simp [lat, ← chart_add]
    unfold f
    simp only [he,envelope_add]
  refine Eq.trans ?_ (unit_shift hf r)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  have hp : Function.Periodic (fun b => envelope (chart (a+r) b) c δ) 1 := by
    intro b
    have he : chart (a+r) (b+1) = chart (a+r) b+lat (0,1) := by simp [lat,← chart_add]
    simp only [he,envelope_add]
  simp_rw [← chart_add,add_comm r a,add_comm s]
  exact unit_shift hp s

/-- Real-linear isometries that permute the triangular lattice. -/
structure Sym (f : ℂ → ℂ) : Prop where
  surj : Function.Surjective f
  add : ∀ x y, f (x+y) = f x+f y
  norm : ∀ x, ‖f x‖ = ‖x‖
  rad : ∀ x, f (radial x) = radial (f x)
  into : ∀ k, ∃ l, f (lat k) = lat l
  onto : ∀ l, ∃ k, f (lat k) = lat l

namespace Sym
variable {f : ℂ → ℂ} (h : Sym f)
include h

lemma sub (x y : ℂ) : f (x-y) = f x-f y := by
  rw [eq_sub_iff_add_eq, ← h.add,sub_add_cancel]

lemma cont : Continuous f := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← h.sub,h.norm,dist_eq_norm]

lemma gap_eq (x : ℂ) : gap (f x) = gap x := by
  obtain ⟨k,hk⟩ := nearest x
  obtain ⟨l,hl⟩ := h.into k
  obtain ⟨m,hm⟩ := nearest (f x)
  obtain ⟨n,hn⟩ := h.onto m
  apply le_antisymm
  · have hu := gap_le (f x) l
    rwa [← hl,← h.sub,h.norm,← hk] at hu
  · rw [hm,← hn,← h.sub,h.norm]
    exact gap_le x n

lemma block (x c : ℂ) (δ : ℝ) : nearBlock (f x) (f c) δ ↔ nearBlock x c δ := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨k,hk⟩ := h.onto l
    use k
    rwa [← hk,← h.sub,← h.rad,← h.add,h.norm,h.gap_eq,h.gap_eq] at hl
  · rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := h.into k
    use l
    rwa [← hl,← h.sub,← h.rad,← h.add,h.norm,h.gap_eq,h.gap_eq]

lemma value (x c : ℂ) (δ : ℝ) : envelope (f x) (f c) δ = envelope x c δ := by
  unfold envelope
  simp only [h.block,← h.add,h.gap_eq]

/-- Averaging over a second independent translate avoids a change of
fundamental domain and works also on the Voronoi boundaries. -/
theorem mean (c : ℂ) (δ : ℝ) : envelopeMean (f c) δ = envelopeMean c δ := by
  let g (p q : ℝ × ℝ) := envelope (f (chart p.1 p.2) + chart q.1 q.2) (f c) δ
  have h1 (p) : (∫ q, g p q ∂square) = envelopeMean (f c) δ :=
    envelope_shift (f (chart p.1 p.2)) (f c) δ
  have h2 (q) : (∫ p, g p q ∂square) = envelopeMean c δ := by
    obtain ⟨x,hx⟩ := h.surj (chart q.1 q.2)
    unfold g
    simp_rw [← hx,← h.add,h.value,add_comm _ x]
    exact envelope_shift x c δ
  have hi : Integrable (Function.uncurry g) (square.prod square) :=
    envelope_integrable_of_measurable
      ((h.cont.measurable.comp (chart_cont.measurable.comp measurable_fst)).add
        (chart_cont.measurable.comp measurable_snd)) _ _
  have he := integral_integral_swap (f := g) hi
  simpa [h1,h2,Measure.real] using he

end Sym

lemma mirror : Sym (conj : ℂ → ℂ) where
  surj := fun z => ⟨conj z,by simp⟩
  add := map_add _
  norm := Complex.norm_conj
  rad := by intro x; simp [radial]
  into := by
    rintro ⟨a,b⟩
    refine ⟨(a+b,-b),?_⟩
    apply Complex.ext <;> simp [lat,chart]; ring
  onto := by
    rintro ⟨a,b⟩
    refine ⟨(a+b,-b),?_⟩
    apply Complex.ext <;> simp [lat,chart]; ring

lemma sixth_lat (a b : ℤ) : rot (1/6)*lat (a,b) = lat (-b,a+b) := by
  have he : 2*Real.pi*(1/6) = Real.pi/3 := by ring
  apply Complex.ext <;> simp only [rot,he,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_three,
    Real.cos_pi_div_three,lat,chart,Int.cast_neg,Int.cast_add]
  · linear_combination -(b:ℝ)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

lemma sixth : Sym (fun x => rot (1/6) * x) where
  surj := by
    intro z
    exact ⟨z/rot (1/6), mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [rot_norm]; norm_num))⟩
  add := mul_add _
  norm := by intro x; rw [norm_mul,rot_norm,one_mul]
  rad := by intro x; simp [radial,rot_norm,mul_div_assoc]
  into := by rintro ⟨a,b⟩; exact ⟨_,sixth_lat a b⟩
  onto := by
    rintro ⟨a,b⟩
    refine ⟨(b+a,-a),?_⟩
    rw [sixth_lat,neg_neg,add_neg_cancel_right]

end Inaba13
