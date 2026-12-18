import Inaba13.RatBook

namespace Inaba13.Reflect
open Inaba13.Short Inaba13.Area Inaba13.Cone
open MeasureTheory Finset

set_option maxHeartbeats 1200000


set_option maxRecDepth 4096
set_option maxHeartbeats 0

def originRow : Row := ⟨[
    ⟨-2/5,.basic false,46441330/100000000⟩,
    ⟨2/5,.basic true,48270256/100000000⟩,
    ⟨1,.basic false,46441330/100000000⟩],141152916/100000000⟩

def origin : Cert := ⟨4115292,originRow,originRow,originRow,originRow,originRow,originRow⟩

theorem origin_test : check ⟨0,0⟩ (1/20) origin = true := by decide +kernel

def narrow (i j k l : ℤ) : Row := ⟨[
    ⟨-1/240,.exclude i j,239/480⟩,
    ⟨1/240,.basic true,1/240+1/10000000⟩,
    ⟨1,.exclude k l,239/480⟩],1+1/10000000⟩

def midCoin : Cert :=
  ⟨1,narrow 1 0 1 0,narrow 1 (-1) 1 0,narrow 1 (-1) 0 0,
    narrow 0 0 0 0,narrow 0 0 0 1,narrow 1 0 0 1⟩

theorem mid_test : check ⟨1,0⟩ (483/262144) midCoin = true := by decide +kernel


lemma smaller (c : ℂ) {e d : ℝ} (h : e ≤ d) : envelopeMean c e ≤ envelopeMean c d :=
  integral_mono (envelope_integrable _ _) (envelope_integrable _ _)
    (fun _ => envelope_mono (by simpa using h))

/-- The weight actually used when a sample rounds to a lattice vector. -/
theorem origin_weight {e : ℝ} (he : e ≤ 1/20) : envelopeMean 0 e ≤ 4115292/10000000 := by
  have h := check_sound (by norm_num [Pt.val,show (⟨0,0⟩ : ℂ) = 0 by rfl])
    (by norm_num) (by norm_num) origin_test
  apply (smaller 0 he).trans
  simpa [Pt.val,origin,show (⟨0,0⟩ : ℂ) = 0 by rfl] using h

/-- The weight of one unit at the midpoint covers d = 98 and d = 260
for scale 2048. -/
theorem mid_weight {e : ℝ} (he : e ≤ 483/262144) :
    envelopeMean A e ≤ 1/10000000 := by
  have h := check_sound (by norm_num [Pt.val,show (⟨1,0⟩ : ℂ) = 1 by rfl])
    (by norm_num) (by norm_num) mid_test
  apply (smaller A he).trans
  simpa [Pt.val,midCoin,A] using h

end Inaba13.Reflect
