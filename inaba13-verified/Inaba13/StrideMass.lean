import Inaba13.StridePlan

/-! Executable verifier of the integer sums. The soundness theorem is
independent of the source and the choice of byte strings. -/
namespace Inaba13.Stride
open Inaba13.Fixed Finset

def atByte (data : ByteArray) (n : ℕ) : ℕ :=
  if h : n < data.size then (data.get n h).toNat else 255

def decode (data : ByteArray) (v : Block) (k : ℤ × ℤ) : ℤ :=
  let t := 3*(k.1.toNat*(v.L/3+1)+k.2.toNat)
  let u := atByte data t + 256 * atByte data (t+1) + 65536 * atByte data (t+2)
  if u = 16777215 then 100000000000000 else (u:ℤ)-5000000

/-- Fixed-point direction vectors are shared by all annuli in the block. -/
def rays (v : Block) : Array (ℤ × ℤ) :=
  Array.ofFn (fun i : Fin (2*v.K) =>
    let x := theta v.K i
    (bits (scaledX x),bits (scaledY x)))

def fastKey (v : Block) (R : Array (ℤ × ℤ)) (q k : ℕ) : ℤ × ℤ :=
  let a := if h : k < R.size then R[k] else (0,0)
  let f (z : ℤ) := ((2*(q:ℤ)+1)*z + turnScale)/(2*turnScale)
  rep v.L (f a.1,f a.2)

def count (v : Block) (R : Array (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (i : ℕ) :=
  (2*v.K).fold (fun k _ z => z + w (fastKey v R (v.index i) k)) (0:ℤ)

def verify (v : Block) (w : ℤ × ℤ → ℤ) : Bool :=
  let R := rays v
  v.n.fold (fun i _ b => b && decide (count v R w i ≤ 2*(v.K:ℤ)*v.target)) true

lemma fastKey_eq (v : Block) (i k : ℕ) (hk : k < 2*v.K) :
    fastKey v (rays v) (v.index i) k = v.key i k := by
  have h : k < (rays v).size := by simpa [rays]
  unfold fastKey
  rw [dif_pos h]
  simp only [rays,Array.getElem_ofFn]
  rfl

lemma sum_fold (n : ℕ) (f : ℕ → ℤ) :
    n.fold (fun i _ z => z + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ,sum_range_succ,ih]

lemma all_fold (n : ℕ) (f : ℕ → Bool) :
    n.fold (fun i _ b => b && f i) true = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

lemma count_eq (v : Block) (w : ℤ × ℤ → ℤ) (i : ℕ) :
    count v (rays v) w i = ∑ k ∈ range (2*v.K), w (v.key i k) := by
  unfold count
  rw [sum_fold _ (fun k => w (fastKey v (rays v) (v.index i) k))]
  exact sum_congr rfl fun k hk => congrArg w (fastKey_eq v i k (mem_range.mp hk))

theorem verify_iff (v : Block) (w : ℤ × ℤ → ℤ) : verify v w = true ↔ v.Mass w := by
  unfold verify Block.Mass
  simp only [all_fold,decide_eq_true_eq,count_eq]

theorem table_of_bytes {v : Block} {data : ByteArray}
    (geometry : v.Entry (decode data v))
    (arithmetic : verify v (decode data v) = true) : v.Checked :=
  ⟨decode data v,geometry,(verify_iff _ _).mp arithmetic⟩

end Inaba13.Stride
