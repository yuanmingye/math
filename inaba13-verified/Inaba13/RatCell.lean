import Inaba13.RatPanels

namespace Inaba13.Reflect
open Inaba13.Short Inaba13.Area Inaba13.Cone
open MeasureTheory Finset

set_option maxHeartbeats 1200000


structure Row where
  sheets : List Sheet
  upper : ℚ

structure Cert where
  weight : ℤ
  a : Row
  b : Row
  f : Row
  g : Row
  h : Row
  i : Row

def passes (n c : Pt) (e : ℚ) (l : Row) : Bool :=
  testRow (n.localPt c) e l.sheets (-1) l.upper

def check (c : Pt) (e : ℚ) (r : Cert) : Bool :=
  decide (r.a.upper+r.b.upper+r.f.upper+r.g.upper+r.h.upper+r.i.upper ≤
    6*(1+(r.weight:ℚ)/10000000)) &&
  passes ⟨1,0⟩ c e r.a &&
  passes ⟨1/2,1/2⟩ c e r.b &&
  passes ⟨-1/2,1/2⟩ c e r.f &&
  passes ⟨-1,0⟩ c e r.g &&
  passes ⟨-1/2,-1/2⟩ c e r.h &&
  passes ⟨1/2,-1/2⟩ c e r.i

noncomputable def amount (c : ℂ) (e : ℝ) (n : ℂ) :=
  ∫ t in Set.Icc (-1:ℝ) 1, slice n c e t

lemma amount_eq (c : ℂ) (e : ℝ) :
    total c e = amount c e A + (amount c e B + (amount c e C +
      (amount c e (-A) + (amount c e (-B) + amount c e (-C))))) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold total axes amount
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton] <;>
    norm_num [A,B,C,Complex.ext_iff] <;> try linarith

lemma passes_sound {n c : Pt} {e : ℚ} {l : Row} {m : ℂ}
    (hc : ‖c.val‖ ≤ 1.2) (he : 0 < (e:ℝ)) (hd : (e:ℝ) ≤ 1/20)
    (h : passes n c e l = true) (hn : n.val = m) (hm : Axis m) :
    amount c.val e m ≤ l.upper := by
  have hp : Parts A (n.localPt c).val e (-1) 1 l.upper := by
    simpa only [Rat.cast_neg,Rat.cast_one] using row_parts (show
      testRow (n.localPt c) e l.sheets (-1) l.upper = true from h)
  rw [Pt.local_val,hn] at hp
  unfold amount
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [rotate_slice hm]
  exact hp.sound aa (by rwa [local_norm hm]) he hd le_rfl (by norm_num) le_rfl

theorem check_sound {c : Pt} {e : ℚ} {r : Cert}
    (hc : ‖c.val‖ ≤ 1.2) (he : 0 < (e:ℝ)) (hd : (e:ℝ) ≤ 1/20)
    (h : check c e r = true) :
    envelopeMean c.val e ≤ (r.weight:ℝ)/10000000 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hz,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := h
  have h0 := passes_sound hc he hd e0 (m := A)
    (by apply Complex.ext <;> norm_num [Pt.val,A]) (by simp [Axis])
  have h1 := passes_sound hc he hd e1 (m := B)
    (by apply Complex.ext <;> norm_num [Pt.val,B]; ring) (by simp [Axis])
  have h2 := passes_sound hc he hd e2 (m := C)
    (by apply Complex.ext <;> norm_num [Pt.val,C]; ring) (by simp [Axis])
  have h3 := passes_sound hc he hd e3 (m := (-A))
    (by apply Complex.ext <;> norm_num [Pt.val,A]) (by simp [Axis])
  have h4 := passes_sound hc he hd e4 (m := (-B))
    (by apply Complex.ext <;> norm_num [Pt.val,B]; ring) (by simp [Axis])
  have h5 := passes_sound hc he hd e5 (m := (-C))
    (by apply Complex.ext <;> norm_num [Pt.val,C]; ring) (by simp [Axis])
  have h₀ := Rat.cast_le (K := ℝ) |>.mpr hz
  push_cast at h₀
  have ht := mean_upper c.val e
  rw [amount_eq] at ht
  linarith only [ht,h₀,h0,h1,h2,h3,h4,h5]

end Inaba13.Reflect
