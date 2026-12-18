import Inaba13.Sides
import Inaba13.Vertices

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

variable {z c : ℂ} {δ : ℝ}

def posCover (c z : ℂ) := 12*(diag c z + sides c z)
def major (c z : ℂ) := posCover c z + posCover (-c) z + bad c z - vertices z

lemma pos_nn (c z : ℂ) : 0 ≤ posCover c z :=
  mul_nonneg (by norm_num) (add_nonneg (stripe_nn ..) (sides_nn ..))

lemma major_out (c : ℂ) (hz : ¬Core z) :
    posCover c z + posCover (-c) z ≤ major c z := by
  have hh := vertices_bound z
  rw [if_neg hz] at hh
  unfold major
  have hb : 0 ≤ bad c z := stripe_nn ..
  linarith

lemma major_nonneg (c : ℂ) (hz : ¬Core z) : 0 ≤ major c z :=
  (add_nonneg (pos_nn ..) (pos_nn ..)).trans (major_out c hz)

lemma pos_int (h : Small c δ) :
    Integrable (posCover c) ∧ (∫ z, posCover c z) ≤ 12*(0.0007168+0.00493) := by
  have hh := (diag_mass h.pos).add (sides_mass c)
  refine ⟨hh.1.const_mul 12, ?_⟩
  unfold posCover
  rw [integral_const_mul,hh.2]
  linarith [sides_cost h.size]

lemma major_int (h : Small c δ) :
    Integrable (major c) ∧ (∫ z, major c z) ≤ -0.00439992 := by
  obtain ⟨hi,hu⟩ := pos_int h
  obtain ⟨hi',hu'⟩ := pos_int h.neg
  obtain ⟨hb,hb'⟩ := bad_mass h.pos
  obtain ⟨hv,hv'⟩ := vertices_mass
  refine ⟨(((hi.add hi').add hb).sub hv),?_⟩
  unfold major
  erw [integral_sub ((hi.add hi').add hb) hv,integral_add (hi.add hi') hb,
      integral_add hi hi',hv',hb']
  linarith

lemma gap_shift (x : ℂ) (k) : gap x = gap (x-lat k) := by
  simpa using gap_add (x-lat k) k

lemma pos_ge (h : Small c δ) (hl : 1 ≤ ‖z‖) (hu : ‖z‖^2 ≤ 79/75)
    (hn : gap z = ‖z‖) (hh : gap (z+c) ≤ ‖z‖ + δ)
    (hb : 1 ≤ gap (radial z+c) + δ) : 12 ≤ posCover c z := by
  have hz : ‖z‖ ≤ 1.027 := by nlinarith
  obtain ⟨l,he⟩ := nearest (z+c)
  rw [he] at hh
  unfold posCover
  apply le_mul_of_one_le_right (by norm_num)
  by_cases hl' : l = 0
  · rw [hl',lat_zero,sub_zero] at hh
    have hr := gap_le (radial z+c) 0
    rw [lat_zero,sub_zero] at hr
    exact le_add_of_le_of_nonneg (diag_ge h hl hz (by linarith) hh) (sides_nn ..)
  · have ht := norm_sub_le (z+c) (z+c-lat l)
    rw [sub_sub_cancel] at ht
    obtain ⟨n,hn',he'⟩ := short_lat hl' (by linarith [norm_add_le z c,h.size,h.tiny])
    have hu' := gap_le z l
    rw [hn,he'] at hu'
    rw [he'] at hh
    exact le_add_of_nonneg_of_le (stripe_nn ..)
      ((side_ge hn'.unit h hu hu' hh).trans (side_le hn' _ _))

lemma envelope_pos (h : Small c δ) {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    envelope (chart a b) c δ ≤ ∑ k ∈ corners, posCover c (chart a b - lat k) := by
  let x := chart a b
  have hnn : 0 ≤ ∑ k ∈ corners, posCover c (chart a b - lat k) :=
    sum_nonneg fun _ _ => pos_nn ..
  unfold envelope
  split_ifs with hfar hhit hres
  · exact hnn
  · linarith
  · obtain ⟨hh,hl,k,hk,hb'⟩ := hres
    have hu := le_of_not_gt hfar
    rw [hk] at hu hl hh
    have hk' := corner_mem ha hb (k := k) (by nlinarith)
    rw [gap_shift (chart a b+c) k,add_sub_right_comm] at hh
    have hn := (gap_shift x k).symm.trans hk
    exact (pos_ge h hl hu hn hh hb').trans
      (single_le_sum (f := fun k => posCover c (chart a b - lat k))
        (fun _ _ => pos_nn ..) hk')
  · exact hnn

lemma bad_ge (h : Small c δ) (hz : Core z)
    (hp : ‖z+c‖ ≤ ‖z‖ + δ) (hm : ‖z+ -c‖ ≤ ‖z‖ + δ) : 1 ≤ bad c z := by
  have ht {v : ℂ} (hv : Small v δ) (hh : ‖z+v‖ ≤ ‖z‖ + δ) :
      U (radial v) z ≤ 0.008 := by
    have hq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [plus_sq hv.pos] at hq
    apply le_of_mul_le_mul_left _ hv.pos
    nlinarith only [hq,hv.pos,sq_nonneg ‖v‖,mul_le_mul hz.2.1 hv.rel hv.nn (by norm_num),
      mul_le_mul hv.tiny hv.rel hv.nn (by norm_num)]
  have hv := ht h.neg hm
  rw [show radial (-c) = -radial c by simp [radial,neg_div],uneg] at hv
  have hu := ht h hp
  have hn := unit_radial h.pos
  apply stripe_ge ⟨by linarith,hu⟩
  refine ⟨?_,le_trans (uv_le hn z).2 hz.2.1⟩
  have hb : (U (radial c) z)^2 ≤ 0.008^2 := by nlinarith
  nlinarith [uv hn z,sq_abs (V (radial c) z),abs_nonneg (V (radial c) z),hz.1]

lemma core_pair (h : Small c δ) {x : ℂ} {k} (hz : Core (x-lat k)) :
    envelope x c δ + envelope x (-c) δ ≤ major c (x-lat k) := by
  have he := (gap_shift x k).trans hz.zero_gap
  have he' (v : ℂ) (hv : ‖v‖ ≤ 1/128) : gap (x+v) = ‖x-lat k+v‖ := by
    rw [gap_shift (x+v) k,add_sub_right_comm,hz.eq_gap hv]
  have hh : 79/75 < gap x^2 := by rw [he]; nlinarith [hz.1]
  have hv := vertices_bound (x-lat k)
  rw [if_pos hz] at hv
  have hp := pos_nn c (x-lat k)
  have hm := pos_nn (-c) (x-lat k)
  have hb : 0 ≤ bad c (x-lat k) := stripe_nn ..
  unfold major envelope
  rw [if_pos hh,if_pos hh,he,he' c h.size,he' (-c) h.neg.size]
  split_ifs with hu hl
  · linarith [bad_ge h hz hu hl]
  all_goals linarith

lemma major_bound (h : Small c δ) {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    envelope (chart a b) c δ + envelope (chart a b) (-c) δ ≤
      ∑ k ∈ corners, major c (chart a b - lat k) := by
  by_cases hcore : ∃ k ∈ corners, Core (chart a b - lat k)
  · obtain ⟨k,hk,hz⟩ := hcore
    rw [← add_sum_erase _ _ hk]
    apply le_add_of_le_of_nonneg (core_pair h hz)
    apply sum_nonneg
    intro l hl
    exact major_nonneg c (fun hz' => (mem_erase.mp hl).1 (core_unique hz' hz))
  · push_neg at hcore
    apply (add_le_add (envelope_pos h ha hb) (envelope_pos h.neg ha hb)).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun k hk => major_out c (hcore k hk)

/-- The paired envelope means are nonpositive for all these displacements.
The estimate is uniform in the direction of c. -/
theorem mean_pair (h : Small c δ) : envelopeMean c δ + envelopeMean (-c) δ ≤ 0 := by
  obtain ⟨hi,hu⟩ := major_int h
  have hs (z : ℂ) (hz : major c z < 0) : ‖z‖ < 1.5 := by
    have hg : Core z := Classical.byContradiction fun hn => hz.not_ge (major_nonneg c hn)
    linarith [hg.2.1]
  obtain ⟨hb,hj⟩ := periodize_nonpos hi (by linarith) hs
  have hbox : ∀ᵐ p ∂square, p ∈ cube := by
    unfold square uniform
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hp := envelope_integrable c δ
  have hm := envelope_integrable (-c) δ
  unfold envelopeMean
  rw [← integral_add hp hm]
  apply le_trans _ hb
  apply integral_mono_ae (hp.add hm) hj
  filter_upwards [hbox] with p hmem
  exact major_bound h hmem.1 hmem.2

end Inaba13.Short
