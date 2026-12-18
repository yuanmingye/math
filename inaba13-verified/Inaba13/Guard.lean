import Inaba13.Coordinates

/-! The maximum of the eight endpoint requirements is a safe affine
upper bound. The denominator sign is handled before any division. -/
noncomputable section
namespace Inaba13.Fast
open Inaba13.Short Inaba13.Area
set_option maxHeartbeats 1400000

namespace Frame
variable {f : Frame} {c : ℂ} {e p q : ℝ} {x y a b m : ℕ} {k : ℤ × ℤ}

lemma min_roof (f : Frame) (a : ℕ) : 1 ≤ sc (f.roof a) := by
  rw [sc,le_div_iff₀ sPos,one_mul]
  exact_mod_cast (show S ≤ f.roof a by rw [roof,large_eq]; exact le_max_left ..)

lemma room_bound (hk : Room k) (f : Frame) :
    ∃ x y, Spot k x y ∧ ∀ a, f.need x y a ≤ f.roof a := by
  unfold Room at hk
  rcases k with ⟨u,v⟩
  simp only at hk
  have h : (2*u+v = -1 ∧ v = -1) ∨ (2*u+v = 1 ∧ v = -1) ∨
      (2*u+v = 3 ∧ v = -1) ∨ (2*u+v = 0 ∧ v = 0) ∨ (2*u+v = 2 ∧ v = 0) ∨
      (2*u+v = -1 ∧ v = 1) ∨ (2*u+v = 1 ∧ v = 1) ∨ (2*u+v = 3 ∧ v = 1) := by omega
  rcases h with h|h|h|h|h|h|h|h
  · refine ⟨1,1,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨3,1,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨5,1,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨2,2,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨4,2,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨1,3,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨3,3,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto
  · refine ⟨5,3,by constructor <;> norm_num <;> omega,?_⟩
    intro a; simp only [roof,large_eq,le_max_iff,le_refl]; tauto


lemma neg_need (hf : Sound f c e) (hs : Spot k x y) (ha : a ≤ T)
    (hd : f.norm x y ≤ 12*f.slack) (hv : f.need x y a ≤ 15000000) :
    line A (lat k-c) (val a) ≤ -4*e := by
  simp only [need,Bool.cond_eq_if,Nat.beq_eq,Nat.ble_eq,Nat.mul_eq,Nat.sub_eq,
    Nat.add_eq,Nat.sub_eq_zero_of_le hd,if_true] at hv
  split at hv
  next h =>
    have hh : (f.dot x y a:ℝ)+20*f.slack ≤ f.offset := by exact_mod_cast h
    rw [slack_eq hf] at hh
    apply le_of_mul_le_mul_left _ (unit_pos hf)
    rw [← dot_eq hf hs ha]
    linarith
  next => norm_num [S] at hv

lemma pos_norm (hf : Sound f c e) (hs : Spot k x y) (hd : 12*f.slack < f.norm x y) :
    0 < denom (lat k-c) e := by
  have hh : 12*(f.slack:ℝ) < f.norm x y := by exact_mod_cast hd
  rw [norm_eq hf hs,slack_eq hf] at hh
  apply pos_of_mul_pos_right _ (unit_pos hf).le
  unfold denom
  linarith

lemma pos_need (hf : Sound f c e) (hs : Spot k x y) (ha : a ≤ T)
    (hd : 12*f.slack < f.norm x y) (hv : f.need x y a ≤ m) :
    line A (lat k-c) (val a) ≤ sc m * denom (lat k-c) e := by
  let d := f.norm x y-12*f.slack
  have hp : 0 < d := Nat.sub_pos_of_lt hd
  have hz : f.norm x y-12*f.slack ≠ 0 := hp.ne'
  simp only [need,Bool.cond_eq_if,Nat.beq_eq,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,div_eq,
    if_neg hz] at hv
  have h : S*(f.dot x y a - f.offset) ≤ m*d :=
    (ceil_mul _ hp).trans (Nat.mul_le_mul_right _ hv)
  have hu : (S:ℝ)*(↑(f.dot x y a - f.offset : ℕ) : ℝ) ≤ m*(d:ℝ) := by exact_mod_cast h
  have he := (mul_le_mul_of_nonneg_left (sub_nat _ _) sPos.le).trans hu
  unfold d at he
  rw [dot_eq hf hs ha,Nat.cast_sub hd.le,Nat.cast_mul,Nat.cast_ofNat,
      norm_eq hf hs,slack_eq hf] at he
  rw [sc,div_mul_eq_mul_div,le_div_iff₀ sPos]
  apply le_of_mul_le_mul_left _ (unit_pos hf)
  unfold denom
  linarith only [he]

lemma safe (hf : Sound f c e) (ha : a ≤ T) (hb : b ≤ T)
    (hl : f.roof a ≤ 15000000) (hr : f.roof b ≤ 15000000)
    (ea : affine p q (val a) = sc (f.roof a)) (eb : affine p q (val b) = sc (f.roof b)) :
    below A c e (val a) (val b) p q := by
  intro k _
  dsimp only
  rw [ea,eb]
  by_cases hk : Room k
  · obtain ⟨x,y,hs,hh⟩ := room_bound hk f
    rcases lt_or_ge (12*f.slack) (f.norm x y) with hd|hd
    · exact Or.inr ⟨(pos_norm hf hs hd).le,pos_need hf hs ha hd (hh a),
        pos_need hf hs hb hd (hh b)⟩
    exact Or.inl ⟨neg_need hf hs ha hd ((hh a).trans hl),neg_need hf hs hb hd ((hh b).trans hr)⟩
  · have h (t : ℕ) (ht : t ≤ T) :
        0 ≤ denom (lat k-c) e ∧ line A (lat k-c) (val t) ≤ sc (f.roof t)*denom (lat k-c) e := by
      have hi := pair le_rfl ht
      obtain ⟨h₁,h₂⟩ := outside hf.size hf.small (t := val t) ⟨hi.left,hi.right⟩ hk
      exact ⟨h₁,h₂.trans (le_mul_of_one_le_left h₁ (min_roof ..))⟩
    exact Or.inr ⟨(h a ha).1,(h a ha).2,(h b hb).2⟩

lemma price_sound (hf : Sound f c e) (hab : a ≤ b) (hb : b ≤ T) :
    Cone.Paid c e (val a) (val b) (rate (f.price a b)) := by
  have hi := pair hab hb
  rcases eq_or_lt_of_le hi.ord with he|he
  · unfold Cone.Paid; rw [he,intervalIntegral.integral_same,sub_self,zero_mul]
  obtain ⟨p,q,ea,eb⟩ := endpoints he (sc (f.roof a)) (sc (f.roof b))
  have hl : 1 ≤ affine p q (val a) := ea.symm ▸ min_roof f a
  have hr : 1 ≤ affine p q (val b) := eb.symm ▸ min_roof f b
  simp only [price,Bool.cond_eq_if,Bool.and_eq_true,Nat.ble_eq]
  split
  next h =>
    have hcut := fun t ht => below_cut (Or.inl rfl : Axis A) hf.size hf.epos hf.small
      hl hr (safe hf (hab.trans hb) hb h.1 h.2 ea eb) (t := t) ht (hi.mem ht)
    split
    next hh => exact paid_affine hab hb hl hr ea eb (Or.inl ⟨hh,rfl⟩) hcut
    split
    next hh => exact paid_affine hab hb hl hr ea eb (Or.inr ⟨hh,rfl⟩) hcut
    exact paid_basic c e hab hb
  exact paid_basic c e hab hb

end Frame
end Inaba13.Fast
