import Inaba13.Candidate
import Inaba13.Rounded

/-! A terminating pure Lean solver for rational inputs. It checks hints
first and has a very large, provably sufficient finite fallback. The
existence argument is used only in the proof of total correctness. -/
namespace Inaba13.Witness

def scan (ok : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun i => i)
    (fun _ next i => if ok i then i else next (i+1)) n

lemma scan_step (ok : ℕ → Bool) (t k : ℕ) :
    scan ok (t+1) k = if ok k then k else scan ok t (k+1) := rfl

lemma scan_spec (ok : ℕ → Bool) (t k : ℕ)
    (h : ∃ i, k ≤ i ∧ i < k+t ∧ ok i = true) : ok (scan ok t k) = true := by
  induction t generalizing k with
  | zero => obtain ⟨_,_,_,_⟩ := h; omega
  | succ t ih =>
    rw [scan_step]
    split
    · assumption
    · next he =>
      obtain ⟨i,h₁,h₂,h₃⟩ := h
      have hn : k ≠ i := by rintro rfl; exact he h₃
      exact ih _ ⟨i,by omega,by omega,h₃⟩

def direct (d : ℤ) (x : Point) : Point := (scale*x.1/d,scale*x.2/d)

/-- The fallback is intentionally finite; it can be enormous. For actual
data a numerical search should supply a candidate to the first branch. -/
def solve {n : ℕ} (d : ℤ) (p hint : Fin n → Point) : Fin n → Point :=
  if check d p hint then hint else
  if check d p (direct d ∘ p) then direct d ∘ p else
    candidate d p (scan (fun z => check d p (candidate d p z)) (radix^n) 0)

theorem correct (est : Wide.Estimate) {n : ℕ} (hn : n ≤ 13) (d : ℤ) (hd : 0 < d)
    (p hint : Fin n → Point) : check d p (solve d p hint) = true := by
  unfold solve
  split
  · assumption
  split
  · assumption
  obtain ⟨z,hz,he⟩ := bounded hd p (complete est hn d hd p)
  exact scan_spec (fun k => check d p (candidate d p k)) _ _ ⟨z,Nat.zero_le _,by simpa using hz,he⟩

end Inaba13.Witness
