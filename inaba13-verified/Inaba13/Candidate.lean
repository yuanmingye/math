import Inaba13.IntSpec

/-!
A total search domain, independent of the magnitude or common denominator
of the inputs. An index supplies two base-200000001 digits per point.
The checked hint is the practical route; exhaustive search only witnesses
computability and a finite deterministic bound.
-/
namespace Inaba13.Witness

set_option maxHeartbeats 1200000

def width : ℕ := 200000001
def radix : ℕ := width * width

def start (d x : ℤ) := scale*x/d - scale
def atDigit (d x : ℤ) (i : ℕ) := start d x + (i:ℤ)
def pairAt (d : ℤ) (p : Point) (z : ℕ) : Point :=
  (atDigit d p.1 (z % width),atDigit d p.2 (z / width))

def candidate (d : ℤ) {n : ℕ} : (Fin n → Point) → ℕ → Fin n → Point :=
  Nat.rec (motive := fun m => (Fin m → Point) → ℕ → Fin m → Point)
    (fun _ _ => Fin.elim0)
    (fun m prev p z => Fin.cons (α := fun _ : Fin (m+1) => Point)
      (pairAt d (p 0) (z % radix)) (prev (fun i => p i.succ) (z / radix))) n

lemma candidate_succ (d : ℤ) {n : ℕ} (p : Fin (n+1) → Point) (z : ℕ) :
    candidate d p z = Fin.cons (α := fun _ : Fin (n+1) => Point)
      (pairAt d (p 0) (z % radix)) (candidate d (fun i : Fin n => p i.succ) (z / radix)) := rfl

lemma coord_digit {d : ℤ} (hd : 0 < d) (x a : ℤ)
    (h : (scale*x-d*a)^2 < ((scale-4)*d)^2) :
    ∃ i : ℕ, i < width ∧ atDigit d x i = a := by
  have hs : 0 < (scale-4)*d := mul_pos (by decide) hd
  have hu : |scale*x-d*a| < (scale-4)*d := by
    rwa [← sq_lt_sq₀ (abs_nonneg _) hs.le,sq_abs]
  rw [abs_lt] at hu
  have hl : a-scale ≤ scale*x/d := by
    rw [Int.le_ediv_iff_mul_le hd]
    linarith only [hu.1,hd]
  have hr : scale*x/d < a+scale := by
    rw [Int.ediv_lt_iff_lt_mul hd]
    linarith only [hu.2,hd]
  have hv : 0 ≤ a-start d x := by unfold start; omega
  refine ⟨(a-start d x).toNat,(Int.toNat_lt hv).mpr ?_,?_⟩
  · unfold width
    unfold start
    have he : scale = 100000000 := rfl
    omega
  · rw [atDigit,Int.toNat_of_nonneg hv]
    omega

lemma pair_digit {d : ℤ} (hd : 0 < d) (p c : Point) (h : hit d p c = true) :
    ∃ z, z < radix ∧ pairAt d p z = c := by
  rw [hit,decide_eq_true_eq] at h
  obtain ⟨i,hi,hx⟩ := coord_digit hd p.1 c.1
    (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h)
  obtain ⟨j,hj,hy⟩ := coord_digit hd p.2 c.2
    (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) h)
  have hp : 0 < width := by decide
  refine ⟨i+width*j,?_,?_⟩
  · have hm := Nat.mul_le_mul_left width hj
    change width*(j+1) ≤ width*width at hm
    rw [Nat.mul_add,Nat.mul_one] at hm
    unfold radix
    omega
  · rw [pairAt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hi,Nat.zero_add,hx,hy]

theorem enumerate {d : ℤ} (hd : 0 < d) {n : ℕ} (p c : Fin n → Point)
    (h : ∀ i, hit d (p i) (c i) = true) :
    ∃ z, z < radix^n ∧ candidate d p z = c := by
  induction n with
  | zero => exact ⟨0,by simp,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := pair_digit hd _ _ (h 0)
    obtain ⟨b,hb,hf⟩ := ih (fun i => p i.succ) (fun i => c i.succ) (fun i => h _)
    have hp : 0 < radix := by decide
    refine ⟨a+radix*b,?_,?_⟩
    · rw [pow_succ',Nat.mul_comm radix (radix^n)]
      have hm := Nat.mul_le_mul_right radix hb
      change (b+1)*radix ≤ radix^n*radix at hm
      rw [Nat.add_mul,Nat.one_mul] at hm
      rw [Nat.mul_comm radix b]
      omega
    · rw [candidate_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt ha,Nat.zero_add,he,hf]
      ext i
      all_goals cases i using Fin.cases <;> simp

theorem bounded {d : ℤ} (hd : 0 < d) {n : ℕ} (p : Fin n → Point)
    (h : ∃ c, check d p c = true) :
    ∃ z, z < radix^n ∧ check d p (candidate d p z) = true := by
  obtain ⟨c,hc⟩ := h
  have hh := hc
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hh
  obtain ⟨z,hz,he⟩ := enumerate hd p c (fun i => (hh.2 i).1)
  exact ⟨z,hz,he.symm ▸ hc⟩

end Inaba13.Witness
