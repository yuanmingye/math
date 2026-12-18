import Inaba13.Neighbors
import Inaba13.MassSound
import Inaba13.Reduced

/-! The radial cover. Each schedule entry is responsible for (x,y] in
units of 1/100000. Its actual annuli can extend modestly beyond this range. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Stride
open scoped Classical
set_option maxHeartbeats 1200000

structure Schedule where
  v : Block
  x : ℕ
  y : ℕ

def Schedule.Valid (a : Schedule) : Prop :=
  a.v.Fit ∧ 100000*a.v.p ≤ a.x*a.v.L ∧ a.y*a.v.L ≤ 100000*a.v.stop ∧
  20*(a.v.d+148) ≤ 128*a.v.L ∧
  (a.v.target ≤ 134500 ∨ (a.v.target ≤ 193300 ∧ 196875 ≤ a.x ∧ a.y ≤ 203125)
    ∨ (a.v.target ≤ 173700 ∧ 406250 ≤ a.x))

instance (a : Schedule) : Decidable a.Valid := by unfold Schedule.Valid; infer_instance

def job0 : Schedule := ⟨⟨1216,76,168,0,54,100,134500⟩,6250,20000⟩
def job1 : Schedule := ⟨⟨1216,243,244,0,108,100,134500⟩,20000,40000⟩
def job2 : Schedule := ⟨⟨1216,486,244,0,162,100,134500⟩,40000,60000⟩
def job3 : Schedule := ⟨⟨1216,729,244,0,216,100,134500⟩,60000,80000⟩
def job4 : Schedule := ⟨⟨1216,972,244,0,270,100,134500⟩,80000,100000⟩
def job5 : Schedule := ⟨⟨1216,1216,183,0,310,100,134500⟩,100000,115000⟩
def job6 : Schedule := ⟨⟨1216,1398,366,0,391,100,134500⟩,115000,145000⟩
def job7 : Schedule := ⟨⟨1216,1763,110,0,415,100,134500⟩,145000,154000⟩
def job8 : Schedule := ⟨⟨1216,1872,317,0,485,100,134500⟩,154000,180000⟩
def job9 : Schedule := ⟨⟨1216,2188,206,0,530,100,134500⟩,180000,196875⟩
def job16 : Schedule := ⟨⟨1216,2394,34,0,538,100,193300⟩,196875,199660⟩
def job18 : Schedule := ⟨⟨2560,5111,6,0,1030,106,193300⟩,199660,199880⟩
def job20 : Schedule := ⟨⟨34200,68349,10,7,1201,1365,193300⟩,199880,200274⟩
def job19 : Schedule := ⟨⟨2560,5127,13,0,1035,106,193300⟩,200274,200750⟩
def job17 : Schedule := ⟨⟨1216,2441,29,0,547,100,193300⟩,200750,203125⟩
def job10 : Schedule := ⟨⟨1216,2470,327,0,619,100,134500⟩,203125,230000⟩
def job11 : Schedule := ⟨⟨1216,2796,366,0,700,100,134500⟩,230000,260000⟩
def job12 : Schedule := ⟨⟨1216,3161,366,0,781,100,134500⟩,260000,290000⟩
def job13 : Schedule := ⟨⟨1216,3526,487,0,888,100,134500⟩,290000,330000⟩
def job14 : Schedule := ⟨⟨1216,4012,488,0,996,100,134500⟩,330000,370000⟩
def job15 : Schedule := ⟨⟨1216,4499,441,0,1093,100,134500⟩,370000,406250⟩
def job21 : Schedule := ⟨⟨832,3380,260,1,460,246,173700⟩,406250,500000⟩
def job22 : Schedule := ⟨⟨832,4160,139,1,506,246,173700⟩,500000,550000⟩
def job23 : Schedule := ⟨⟨832,4576,139,1,552,246,173700⟩,550000,600000⟩
def job24 : Schedule := ⟨⟨832,4992,278,1,644,246,173700⟩,600000,700000⟩
def job25 : Schedule := ⟨⟨832,5824,278,1,736,246,173700⟩,700000,800000⟩
def job26 : Schedule := ⟨⟨832,6656,278,1,828,246,173700⟩,800000,900000⟩
def job27 : Schedule := ⟨⟨832,7488,278,1,920,246,173700⟩,900000,1000000⟩
def job28 : Schedule := ⟨⟨832,8320,278,1,1012,246,173700⟩,1000000,1100000⟩
def job29 : Schedule := ⟨⟨832,9152,416,1,1150,246,173700⟩,1100000,1250000⟩
def job30 : Schedule := ⟨⟨912,11400,274,2,569,498,173700⟩,1250000,1400000⟩
def job31 : Schedule := ⟨⟨912,12768,365,2,651,498,173700⟩,1400000,1600000⟩
def job32 : Schedule := ⟨⟨912,14592,365,2,732,498,173700⟩,1600000,1800000⟩
def job33 : Schedule := ⟨⟨912,16416,365,2,813,498,173700⟩,1800000,2000000⟩
def job34 : Schedule := ⟨⟨912,18240,365,2,894,498,173700⟩,2000000,2200000⟩
def job35 : Schedule := ⟨⟨912,20064,365,2,976,498,173700⟩,2200000,2400000⟩
def job36 : Schedule := ⟨⟨912,21888,365,2,1057,498,173700⟩,2400000,2600000⟩
def job37 : Schedule := ⟨⟨912,23712,365,2,1138,498,173700⟩,2600000,2800000⟩
def job38 : Schedule := ⟨⟨912,25536,365,2,1219,498,173700⟩,2800000,3000000⟩
def job39 : Schedule := ⟨⟨912,27360,365,2,1301,498,173700⟩,3000000,3200000⟩
def job40 : Schedule := ⟨⟨912,29184,365,2,1382,498,173700⟩,3200000,3400000⟩
def job41 : Schedule := ⟨⟨912,31008,365,2,1463,498,173700⟩,3400000,3600000⟩
def job42 : Schedule := ⟨⟨912,32832,365,2,1545,498,173700⟩,3600000,3800000⟩
def job43 : Schedule := ⟨⟨912,34656,365,2,1626,498,173700⟩,3800000,4000000⟩
def job44 : Schedule := ⟨⟨912,36480,365,2,1707,498,173700⟩,4000000,4200000⟩
def job45 : Schedule := ⟨⟨912,38304,365,2,1788,498,173700⟩,4200000,4400000⟩
def job46 : Schedule := ⟨⟨912,40128,365,2,1870,498,173700⟩,4400000,4600000⟩
def job47 : Schedule := ⟨⟨912,41952,365,2,1951,498,173700⟩,4600000,4800000⟩

def jobs : List Schedule :=
  [job0, job1, job2, job3, job4, job5, job6, job7, job8, job9, job16, job18, job20, job19,
   job17, job10, job11, job12, job13, job14, job15, job21, job22, job23, job24, job25, job26,
   job27, job28, job29, job30, job31, job32, job33, job34, job35, job36, job37, job38, job39,
   job40, job41, job42, job43, job44, job45, job46, job47]

def chainTest (l : List Schedule) : ℕ × Bool :=
  l.foldr (fun a s => (a.x,decide (a.Valid ∧ a.y = s.1) && s.2)) (4800000,true)

theorem connected : chainTest jobs = (6250,true) := by decide +kernel

theorem counts :
    (jobs.map (fun a => a.v.n)).sum = 13716 ∧
    (jobs.map (fun a => a.v.n*(2*a.v.K))).sum = 26071712 := by decide +kernel

lemma Schedule.tolerance {a : Schedule} (ha : a.Valid) : Fast.tolerance a.v ≤ 1/20 := by
  have hl : (0:ℝ) < a.v.L := by exact_mod_cast ha.1.1
  have hh : 20*((a.v.d:ℝ)+148) ≤ 128*a.v.L := by exact_mod_cast ha.2.2.2.1
  unfold Fast.tolerance tol
  push_cast
  field_simp
  linarith

lemma Schedule.bound {a : Schedule} (h : a.Valid) (hs : a.v.Sums)
    {r : ℝ} (hx : (a.x:ℝ)/100000 < r) (hy : r ≤ (a.y:ℝ)/100000) :
    circleCorrection r ≤ Wide.ceiling r := by
  obtain ⟨hv,ha,hb,_,ht⟩ := h
  have hl : (0:ℝ) < a.v.L := by exact_mod_cast hv.1
  have h₁ : (a.v.p:ℝ)/a.v.L ≤ a.x/100000 := by
    rw [div_le_div_iff₀ hl (by norm_num),mul_comm _ (100000:ℝ)]
    exact_mod_cast ha
  have h₂ : (a.y:ℝ)/100000 ≤ a.v.stop/a.v.L := by
    rw [div_le_div_iff₀ (by norm_num) hl,mul_comm _ (100000:ℝ)]
    exact_mod_cast hb
  apply (Block.upper hv hs (h₁.trans hx.le) (hy.trans h₂)).trans
  rcases ht with h|⟨h,h₃,h₄⟩|⟨h,h₃⟩
  · have hh : (a.v.target:ℝ) ≤ 134500 := by exact_mod_cast h
    unfold Wide.ceiling
    split_ifs <;> linarith
  · have hh : (a.v.target:ℝ) ≤ 193300 := by exact_mod_cast h
    have h₅ : (196875:ℝ) ≤ a.x := by exact_mod_cast h₃
    have h₆ : (a.y:ℝ) ≤ 203125 := by exact_mod_cast h₄
    rw [Wide.ceiling,if_pos (show critical r from ⟨by linarith,by linarith⟩)]
    linarith
  · have hh : (a.v.target:ℝ) ≤ 173700 := by exact_mod_cast h
    have h₅ : (406250:ℝ) ≤ a.x := by exact_mod_cast h₃
    unfold Wide.ceiling
    split_ifs <;> linarith

lemma chain (l : List Schedule) (h : (chainTest l).2 = true)
    (hs : ∀ a ∈ l, a.Valid → a.v.Sums)
    {r : ℝ} (hr : ((chainTest l).1:ℝ)/100000 < r) (hu : r ≤ 48) :
    circleCorrection r ≤ Wide.ceiling r := by
  induction l with
  | nil =>
    change (4800000:ℝ)/100000 < r at hr
    linarith
  | cons a l ih =>
    change (decide (a.Valid ∧ a.y = (chainTest l).1) && (chainTest l).2) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ha,he⟩,hh⟩ := h
    rcases le_or_gt r ((a.y:ℝ)/100000) with h|h
    · exact Schedule.bound ha (hs a (by simp) ha) hr h
    rw [he] at h
    exact ih hh (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h

theorem estimate_of_jobs (hs : ∀ a ∈ jobs, a.Valid → a.v.Sums) : Wide.Estimate := by
  intro r hr hu
  rcases le_or_gt r (1/16) with hm|hm
  · apply (small_radius hr hm).trans
    unfold ceilingPair Wide.ceiling
    split_ifs <;> norm_num
  exact chain jobs (by rw [connected]) hs (by rw [connected]; norm_num; linarith) hu

lemma Schedule.from_check {a : Schedule} {w : ℕ → ℕ} {x y : ℕ} (ha : a.Valid)
    (hw : Certified a.v.L (a.v.d+148) w)
    (hd : checkRays a.v.K x y = true)
    (hm : MassTree w a.v.L a.v.step x y (2*a.v.K) (2*a.v.K*(S+a.v.target))
      (a.v.p+a.v.u) a.v.n) : a.v.Sums :=
  Prepared.sums ⟨hw,hd,hm⟩ ha.1 (Schedule.tolerance ha)

end Inaba13.Fast
