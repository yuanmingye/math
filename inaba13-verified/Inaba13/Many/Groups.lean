import Inaba13.Many.Counting
import Inaba13.Repeat

/-! Sharpen the bounds on the same events as the main theorem. -/
noncomputable section
namespace Inaba13.Many
open MeasureTheory Finset Deep
open scoped Classical
set_option maxHeartbeats 1500000

section
variable {ι : Type*} [Fintype ι]

lemma low_from_mean (p : ι → ℂ) (hn : 2 ≤ Fintype.card ι) (b : ℝ)
    (hc : (∫ u, Deep.cap p u ∂sample) < b * ((Fintype.card ι - 1 : ℕ):ℝ)) :
    1-b < sample.real (low p) := by
  let m := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hpos : 0 < m := by unfold m; exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  have hf : Integrable (fun u => m * (low p)ᶜ.indicator (1 : Ω → ℝ) u) sample :=
    ((integrable_const (μ := sample) (1 : ℝ)).indicator (low_meas p).compl).const_mul m
  have hl := integral_mono hf (Deep.cap_int p) (fun u => by
    dsimp only
    by_cases hu : u ∈ (low p)ᶜ
    · rw [Set.indicator_of_mem hu,Pi.one_apply,mul_one]
      exact le_min (le_of_not_gt hu) le_rfl
    · rw [Set.indicator_of_notMem hu,mul_zero]
      exact le_min (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (score_range _ _).1) hpos.le)
  rw [integral_const_mul,integral_indicator_one (low_meas p).compl,
      measureReal_compl (low_meas p),show sample.real Set.univ = 1 by simp [Measure.real]] at hl
  have ht : m * (1-sample.real (low p)) < b*m := hl.trans_lt hc
  by_contra! he
  nlinarith only [he,hpos,ht]

theorem low_probability (est : Wide.Estimate) (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00970899 < sample.real (low p) := by
  have h := low_from_mean p hn _ (mean p est hp hd hn hm)
  linarith only [h]

lemma low_to_angle (p : ι → ℂ) (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    sample.real (low p) ≤ uniform.real (goodAngles p) := by
  let B := goodAngles p ×ˢ (Set.univ : Set (ℝ × ℝ))
  have hb : sample.real B = uniform.real (goodAngles p) := by
    simp only [Measure.real,B,sample,Measure.prod_prod,measure_univ,mul_one]
  rw [← hb]
  refine measureReal_mono fun u hu => ⟨?_,Set.mem_univ _⟩
  by_contra h
  change trial p u < ((Fintype.card ι-1:ℕ):ℝ) at hu
  apply not_le.mpr hu
  apply noShift_total _ hn hm
  intro b
  by_contra! hh
  apply h
  refine ⟨chart u.2.1 u.2.2+b, fun i => ?_⟩
  rw [← add_assoc]
  exact hh i

theorem angles (est : Wide.Estimate) (p : ι → ℂ)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p i) (p j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00970899 < uniform.real (goodAngles p) := by
  exact (low_probability est p hp hd hn hm).trans_le (low_to_angle p hn hm)

variable (x : ι → ℂ)

theorem quantitative (est : Wide.Estimate)
    (hp : Function.Injective x) (hd : ∀ i j, dist (x i) (x j) ≤ 48)
    (hn : 2 ≤ Fintype.card ι) (hm : Fintype.card ι ≤ 13) :
    0.00000002309 < sample.real (goodTrials x) := by
  have he := mean x est hp hd hn hm
  have h := Joint.average x hm
  have hs : (0:ℝ) < ((Fintype.card ι - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι - 1 by omega)
  unfold Joint.coeff Joint.factor at h
  by_contra! h'
  nlinarith only [he,h,hs,h']

theorem near_accepted (est : Wide.Estimate)
    (hp : Function.Injective x) (hd : ∀ i j, dist (x i) (x j) ≤ 48)
    (hn : Fintype.card ι = 13) (hne : ∀ i, ∃ j, i ≠ j ∧ dist (x i) (x j) < 4) :
    0.010573 < sample.real (Repair.accepted x) := by
  have he := near_mean x est hp hd hn hne
  have h := Repair.average x hn.le
  rw [hn] at he h
  norm_num at he h
  linarith only [he,h]

end

theorem arbitrary (est : Wide.Estimate) {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hd : ∀ i j, dist (p i) (p j) ≤ 48) (hn : Fintype.card ι ≤ 13) :
    0.00970899 < uniform.real (goodAngles p) ∧
    0.00000002309 < sample.real (goodTrials p) := by
  let s := univ.image p
  have hs : Small s := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hd i j
  obtain ⟨t,ht,hs',ha,hb⟩ := Joint.enlarge s hs (card_image_le.trans (by simpa using hn))
  let q : t → ℂ := fun i => i.val
  have ha' : 2 ≤ Fintype.card t := by rwa [Fintype.card_coe]
  have hb' : Fintype.card t ≤ 13 := by rwa [Fintype.card_coe]
  have hq : ∀ i j, dist (q i) (q j) ≤ 48 := fun i j => hs' _ i.property _ j.property
  have hp (i : ι) : p i ∈ t := ht (mem_image_of_mem p (mem_univ i))
  constructor
  · apply lt_of_lt_of_le (angles est q Subtype.val_injective hq ha' hb')
    refine measureReal_mono ?_
    rintro u ⟨b,h⟩
    exact ⟨b,fun i => h ⟨p i,hp i⟩⟩
  · apply lt_of_lt_of_le (quantitative q est Subtype.val_injective hq ha' hb')
    exact measureReal_mono fun _ h i => h ⟨p i,hp i⟩

open Groups Repair

def Near (s : Finset ℂ) := ∀ i : s, ∃ j : s, i ≠ j ∧ dist i.val j.val < 4

/-- If the entire budget of thirteen points goes to one group, ensure it
has no isolated point. A single proper split suffices for this purpose. -/
theorem plan (s : Finset ℂ) (hn : s.card ≤ 13) :
    ∃ B, Plan s B ∧ ∀ b ∈ B, b.card = 13 → Near b := by
  by_cases hcut : ∃ t : Finset ℂ, t ⊂ s ∧ t.Nonempty ∧ Apart t (s \ t)
  · obtain ⟨t,ht,ht',hd⟩ := hcut
    have hu := sdiff_ssubset ht.1 ht'
    obtain ⟨B,hB⟩ := decompose t ((card_le_card ht.1).trans hn)
    obtain ⟨C,hC⟩ := decompose _ ((card_le_card hu.1).trans hn)
    have hg := combine hB hC ht' (sdiff_nonempty.mpr ht.2) hd
    rw [union_sdiff_of_subset ht.1] at hg
    refine ⟨B ∪ C,hg,?_⟩
    intro b hb he
    rcases mem_union.mp hb with hb|hb
    · have h := (card_le_card (hB.within hb)).trans_lt (card_lt_card ht)
      omega
    · have h := (card_le_card (hC.within hb)).trans_lt (card_lt_card hu)
      omega
  push_neg at hcut
  refine ⟨{s},single (small_of_no_cut s hn hcut),?_⟩
  intro b hb he
  obtain rfl := mem_singleton.mp hb
  intro i
  have hproper : ({i.val} : Finset ℂ) ⊂ b :=
    ⟨singleton_subset_iff.mpr i.property,by
      intro h
      have := card_le_card h
      simp [he] at this⟩
  have h := hcut {i.val} hproper (singleton_nonempty _)
  by_contra! he'
  apply h
  intro x hx y hy
  rw [mem_singleton.mp hx]
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  exact he' ⟨y,hy₁⟩ (fun h => hy₂ (mem_singleton.mpr (congrArg Subtype.val h.symm)))

lemma grant (est : Wide.Estimate) (s : Finset ℂ) (hd : Small s) (hn : s.card ≤ 13)
    (hclose : s.card = 13 → Near s) :
    0.010573 < 0.75 ^ (13 - s.card) * sample.real (attempt s) := by
  by_cases hu : s.card ≤ 10
  · obtain ⟨hi,he⟩ := Test.mean_chance attempt attempt_meas s
    have hm := integral_mono (integrable_const _) hi (fun t => Repair.ten s t hu)
    rw [integral_const,he] at hm
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity :
      (0:ℝ) ≤ 0.75^(13-s.card)))
    rw [← pow_add,Nat.sub_add_cancel hn]
    norm_num
  let p := fun i : s => i.val
  have hp : ∀ i j, dist (p i) (p j) ≤ 48 := fun i j => hd _ i.property _ j.property
  have hm : Fintype.card s ≤ 13 := by rwa [Fintype.card_coe]
  have hs : 2 ≤ Fintype.card s := by rw [Fintype.card_coe]; omega
  by_cases h₁ : s.card = 13
  · simpa [h₁,attempt,p] using near_accepted p est Subtype.val_injective hp
      (by rwa [Fintype.card_coe]) (hclose h₁)
  have h := Repair.average p hm
  have hle := Deep.cap_le p
  have he := (Wide.expected_le p est Subtype.val_injective hp).trans_lt
    (Wide.cost_twelve p hs (by rw [Fintype.card_coe]; omega))
  have hpos : (0:ℝ) < ((Fintype.card s - 1 : ℕ):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card s - 1 by omega)
  have hg : 0.056 < sample.real (accepted p) := by
    by_contra! h'
    nlinarith only [he,h,hpos,h',hle]
  have hh : (0.75:ℝ)^2 ≤ 0.75^(13-s.card) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact lt_of_lt_of_le (by norm_num : (0.010573:ℝ) < 0.75^2*0.056)
    (mul_le_mul hh hg.le (by norm_num) (by positivity))

variable {s : Finset ℂ} {B : Finset (Finset ℂ)} {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {θ : B → A → ℝ}

theorem grouped (est : Wide.Estimate) (plan : Plan s B) (hs : s.card ≤ 13)
    (hclose : ∀ b ∈ B, b.card = 13 → Near b)
    (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) :
    0.010573 < (μ.prod (shifts B)).real (Test.allPass B attempt θ) := by
  obtain ⟨i,hi,hj,hn⟩ := plan.main hs
  exact (grant est i.val (plan.small _ i.property) hi (hclose _ i.property)).trans_le
    (Test.coupled_lower attempt attempt_meas Repair.ten hθ i hj hn)

section
open Margin

lemma direct_near (est : Wide.Estimate) (s : Finset ℂ) (hd : Small s)
    (h₁ : s.card = 13) (hc : Near s) :
    0.00000003859 < sample.real (pass s 1) ∧
    0.00000003547 < sample.real (pass s radius) := by
  let p := fun i : s => i.val
  have hp : ∀ i j, dist (p i) (p j) ≤ 48 := fun i j => hd _ i.property _ j.property
  have hn : Fintype.card s = 13 := by rwa [Fintype.card_coe]
  have he := near_mean p est Subtype.val_injective hp hn hc
  have h := Joint.average p hn.le
  unfold Joint.coeff Joint.factor at h
  rw [hn] at h he
  norm_num at h he
  rw [pass_one,pass_margin]
  change 0.00000003859 < sample.real (goodTrials p) ∧
    0.00000003547 < sample.real (safeTrials p)
  have htrial : 0.00000003859 < sample.real (goodTrials p) := by linarith only [h,he]
  exact ⟨htrial,by linarith only [htrial,loss_total p hn.le]⟩

lemma direct_allowance (s : Finset ℂ) (r : ℝ) (est : Wide.Estimate) (hd : Small s) (hn : s.card ≤ 13)
    {c : ℝ} (hr : radius ≤ r) (hc : c ≤ 0.00000004)
    (h₁ : s.card = 13 → c < sample.real (pass s r)) :
    c < 0.75 ^ (13 - s.card) * sample.real (pass s r) := by
  rcases lt_or_eq_of_le hn with hn'|hn'
  · by_cases hu : s.card ≤ 10
    · obtain ⟨hi,he⟩ := Groups.mean_chance s r
      have hm := integral_mono (integrable_const _) hi (fun t => Groups.ten s r t hr hu)
      rw [integral_const,he] at hm
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hm (by positivity :
        (0:ℝ) ≤ 0.75^(13-s.card)))
      rw [← pow_add,Nat.sub_add_cancel hn]
      norm_num
      linarith
    have h := twelve s r est hd (by omega) (by omega) hr
    have hh : (0.75:ℝ)^2 ≤ 0.75^(13-s.card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h' := mul_le_mul hh h.le (by norm_num) (by positivity)
    exact lt_of_lt_of_le (by linarith) h'
  · simpa [hn'] using h₁ hn'

theorem direct (est : Wide.Estimate) (pl : Plan s B) (hs : s.card ≤ 13)
    (hc : ∀ b ∈ B, b.card = 13 → Near b)
    (hθ : ∀ i, MeasurePreserving (θ i) μ uniform) :
    0.00000003859 < (μ.prod (shifts B)).real (successful B 1 θ) ∧
    0.00000003547 < (μ.prod (shifts B)).real (successful B radius θ) := by
  obtain ⟨i,hi,hj,hn⟩ := pl.main hs
  have hd := pl.small _ i.property
  have hbig := fun h => direct_near est i.val hd h (hc _ i.property h)
  constructor
  · refine lt_of_lt_of_le ?_ (coupled_lower hθ smaller.le i hj hn)
    exact direct_allowance i.val 1 est hd hi smaller.le (by norm_num) (fun h => (hbig h).1)
  · refine lt_of_lt_of_le ?_ (coupled_lower hθ le_rfl i hj hn)
    exact direct_allowance i.val radius est hd hi le_rfl (by norm_num) (fun h => (hbig h).2)

end

end Inaba13.Many
