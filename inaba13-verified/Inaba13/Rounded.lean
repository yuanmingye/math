import Inaba13.RepairCover
import Inaba13.IntSpec

/-! Quantize *the centres*, leaving arbitrary real input points untouched.
This also gives a complete integer certificate format for rational inputs. -/
noncomputable section
namespace Inaba13.Witness
open Finset
open scoped Classical
set_option maxHeartbeats 950000

def snap8 (z : ℂ) : Point :=
  (round (100000000*z.re),round (100000000*z.im))

lemma coord (x : ℝ) :
    |x - (round (100000000*x) : ℝ)/100000000| ≤ 1/200000000 := by
  have h := abs_sub_round (100000000*x)
  rw [abs_le] at h ⊢
  constructor <;> linarith

lemma snap8_error (z : ℂ) : dist z (grid (snap8 z)) ≤ 1/100000000 := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,grid,decode,scale,snap8]
  push_cast
  linarith only [coord z.re,coord z.im]

theorem lattice (est : Wide.Estimate) {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (hn : Fintype.card ι ≤ 13) : ∃ c : ι → Point, Geometry p c := by
  have hh : (univ.image p).card ≤ 13 := card_image_le.trans (by simpa using hn)
  obtain ⟨C,_,ha,hb⟩ := Repair.separated est (univ.image p) hh
  choose f hf hg using fun i => hb (p i) (mem_image_of_mem p (mem_univ i))
  refine ⟨fun i => snap8 (f i),fun i => ?_,fun i j hij => ?_⟩
  · exact lt_of_le_of_lt (dist_triangle (p i) (f i) (grid (snap8 (f i))))
      (by linarith only [hg i, snap8_error (f i)])
  · have h : f i ≠ f j := fun e => hij (congrArg snap8 e)
    have he := dist_triangle4 (f i) (grid (snap8 (f i))) (grid (snap8 (f j))) (f j)
    have h' := snap8_error (f j)
    rw [dist_comm] at h'
    linarith only [he,h',snap8_error (f i),ha _ (hf i) _ (hf j) h]

theorem complete (est : Wide.Estimate) {n : ℕ} (hn : n ≤ 13)
    (d : ℤ) (hd : 0 < d) (p : Fin n → Point) :
    ∃ c : Fin n → Point, check d p c = true := by
  obtain ⟨c,hc⟩ := lattice est (decode d ∘ p) (by simpa using hn)
  exact ⟨c,check_iff.mpr ⟨hd,hc⟩⟩

end Inaba13.Witness
