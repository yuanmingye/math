import Inaba13.Reduced
import Inaba13.RatCell

namespace Inaba13.Reflect
open Inaba13.Short Inaba13.Area Inaba13.Cone
open MeasureTheory Finset

set_option maxHeartbeats 1200000


open Inaba13.Stride Inaba13.Fixed

def center (v : Block) (k : ℤ × ℤ) : Pt :=
  ⟨(2*(k.1:ℚ)+k.2)/v.L,(k.2:ℚ)/v.L⟩

def delta (v : Block) : ℚ := ((v.d:ℚ)+223)/(128*v.L)

lemma center_val (v : Block) (k : ℤ × ℤ) : (center v k).val = snap v.L k := by
  apply Complex.ext <;> simp [center,Pt.val,snap,chart]
  ring

lemma delta_val (v : Block) : (delta v:ℝ) = v.tol := by
  unfold delta Block.tol; push_cast; rfl

/-- Any missing or invalid cell receives a valid upper bound of 12.
Thus an omission can never lower the sum used for the final decision. -/
def fallback : ℤ := 120000000

lemma fallback_sound (c : ℂ) (e : ℝ) : envelopeMean c e ≤ (fallback:ℝ)/10000000 := by
  have h (z : ℂ) : envelope z c e ≤ 12 := by
    unfold envelope; split_ifs <;> norm_num
  apply (integral_mono (envelope_integrable c e) (integrable_const (12:ℝ))
    (fun p => h (chart p.1 p.2))).trans
  norm_num [fallback,integral_const,Measure.real]

def chargeAt (v : Block) (x y : ℕ) (r : Option Cert) : ℤ :=
  match r with
  | none => fallback
  | some row => if check (center v (x,y)) (delta v) row then row.weight else fallback

lemma chargeAt_sound {a : Job} (ha : a.Valid) {x y : ℕ}
    (hk : Wedge a.v.L (x,y)) (r : Option Cert) :
    envelopeMean (snap a.v.L (x,y)) a.v.tol ≤ (chargeAt a.v x y r:ℝ)/10000000 := by
  cases r with
  | none => exact fallback_sound _ _
  | some row =>
    simp only [chargeAt]
    split
    · next h =>
      have hc := check_sound (c := center a.v (x,y)) (e := delta a.v)
        (by rw [center_val]; exact wedge_size ha.1.1 hk)
        (by rw [delta_val]; exact Block.tol_pos ha.1)
        (by rw [delta_val]; exact Job.small ha) h
      rwa [center_val,delta_val] at hc
    · exact fallback_sound _ _

abbrev Table := Array (Array (Option Cert))
abbrev Book := Array Table

def makeTable (v : Block) (t : Table) : Array (Array ℤ) :=
  t.mapIdx (fun x r => r.mapIdx (chargeAt v x))

def getWeight (w : Array (Array ℤ)) (k : ℤ × ℤ) : ℤ :=
  if hx : k.1.toNat < w.size then
    let r := w[k.1.toNat]
    if hy : k.2.toNat < r.size then r[k.2.toNat] else fallback
  else fallback

theorem makeTable_sound {a : Job} (ha : a.Valid) (t : Table) :
    a.v.Entry (getWeight (makeTable a.v t)) := by
  intro k hk _
  obtain ⟨x,y⟩ := k
  have hy : 0 ≤ y := hk.1
  have hx : 0 ≤ x := hy.trans hk.2.1
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hy
  simp only [getWeight,makeTable,Int.toNat_natCast]
  split
  · simp only [Array.getElem_mapIdx]
    split
    · exact chargeAt_sound ha hk _
    · exact fallback_sound _ _
  · exact fallback_sound _ _

/-- Index tables by the lower endpoint in units of 1/32. -/
def tableFor (b : Book) (a : Job) : Table := if h : a.x < b.size then b[a.x] else #[]

def accepts (b : Book) : Bool :=
  plan.all (fun a =>
    let w := makeTable a.v (tableFor b a)
    verify a.v (getWeight w))

theorem sound {b : Book} (h : accepts b = true) : AnnulusEstimate := by
  apply annulus_from_blocks
  intro a ha hv
  have h₁ := List.all_eq_true.mp h a ha
  exact Block.checked_sums hv.1 ⟨_,makeTable_sound hv (tableFor b a),(verify_iff _ _).mp h₁⟩

end Inaba13.Reflect
