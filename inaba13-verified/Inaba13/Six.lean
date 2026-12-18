import Inaba13.Planar

noncomputable section
namespace Inaba13.Short
open MeasureTheory Finset
open scoped Classical

def A : ℂ := ⟨1,0⟩
def B : ℂ := ⟨1/2,Real.sqrt 3/2⟩
def C : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def Axis (n : ℂ) := n = A ∨ n = B ∨ n = C ∨ n = -A ∨ n = -B ∨ n = -C

lemma rt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sq_unit {n : ℂ} (h : n.re^2+n.im^2=1) : ‖n‖ = 1 := by
  nlinarith [norm_nonneg n, ns n]

lemma a_unit : ‖A‖ = 1 := sq_unit (by norm_num [A])
lemma b_unit : ‖B‖ = 1 := sq_unit (by simp only [B]; nlinarith [rt])
lemma c_unit : ‖C‖ = 1 := sq_unit (by simp only [C]; nlinarith [rt])

lemma Axis.unit {n} (hn : Axis n) : ‖n‖ = 1 := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [a_unit,b_unit,c_unit]

lemma short_lat {k : ℤ × ℤ} (hk : k ≠ 0) (h : ‖lat k‖ < 2.5) :
    ∃ n, Axis n ∧ lat k = 2*n := by
  rcases k with ⟨m,n⟩
  have he : ‖lat (m,n)‖^2 = 4*((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) := by
    rw [ns]; simp only [lat,chart]
    linear_combination (n:ℝ)^2 * rt
  have hu : ((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) < 2 := by
    nlinarith [norm_nonneg (lat (m,n))]
  have hv : m^2 + m*n + n^2 < 2 := by exact_mod_cast hu
  have hs (a b : ℤ) (hi : a^2+a*b+b^2 < 2) : -1 ≤ a ∧ a ≤ 1 := by
    have ha : 3*a^2 < 8 := by nlinarith [sq_nonneg (a+2*b)]
    constructor <;> by_contra! h' <;> nlinarith
  obtain ⟨h1,h2⟩ := hs m n hv
  obtain ⟨h3,h4⟩ := hs n m (by linarith)
  interval_cases m <;> interval_cases n <;> norm_num at hv <;> norm_num at hk
  · exact ⟨-A,by simp [Axis],by apply Complex.ext <;> norm_num [A,lat,chart]⟩
  · exact ⟨C,by simp [Axis],by apply Complex.ext <;> norm_num [C,lat,chart]; ring⟩
  · exact ⟨-B,by simp [Axis],by apply Complex.ext <;> norm_num [B,lat,chart]; ring⟩
  · exact ⟨B,by simp [Axis],by apply Complex.ext <;> norm_num [B,lat,chart]; ring⟩
  · exact ⟨-C,by simp [Axis],by apply Complex.ext <;> norm_num [C,lat,chart]; ring⟩
  · exact ⟨A,by simp [Axis],by apply Complex.ext <;> norm_num [A,lat,chart]⟩

lemma sub_unit {n} (hn : ‖n‖ = 1) (z : ℂ) :
    ‖z-2*n‖^2 = ‖z‖^2 + 4*(1-U n z) := by
  have he := ns n
  rw [hn] at he
  rw [ns,ns]
  simp [U]
  linear_combination 4*he.symm

lemma strict_cell {z : ℂ} (hz : ‖z‖ < 1.2) (hp : ∀ n, Axis n → U n z < 1)
    {k} (hk : k ≠ 0) : ‖z‖ < ‖z-lat k‖ := by
  by_cases h : ‖lat k‖ < 2.5
  · obtain ⟨n,hn,he⟩ := short_lat hk h
    rw [he]
    nlinarith [sub_unit hn.unit z,hp n hn,norm_nonneg (z-2*n)]
  · have ht := norm_sub_le z (z-lat k)
    rw [sub_sub_cancel] at ht
    linarith

def Core (z : ℂ) := 1.027 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.17 ∧ ∀ n, Axis n → U n z ≤ 0.992

lemma Core.strict {z} (hz : Core z) {v : ℂ} (hv : ‖v‖ ≤ 1/128)
    {k} (hk : k ≠ 0) : ‖z+v‖ < ‖z+v-lat k‖ := by
  apply strict_cell (by linarith [norm_add_le z v, hz.2.1]) _ hk
  intro n hn
  rw [show U n (z+v) = U n z + U n v by simp [U]; ring]
  linarith [hz.2.2 n hn,(abs_le.mp (uv_le hn.unit v).1).2]

lemma Core.eq_gap {z} (hz : Core z) {v : ℂ} (hv : ‖v‖ ≤ 1/128) :
    gap (z+v) = ‖z+v‖ := by
  obtain ⟨k,hk⟩ := nearest (z+v)
  by_cases he : k = 0
  · simpa [he] using hk
  · have hu := gap_le (z+v) 0
    simp only [lat_zero,sub_zero] at hu
    linarith [hz.strict hv he]

lemma Core.zero_gap {z} (hz : Core z) : gap z = ‖z‖ := by
  simpa using hz.eq_gap (v := 0) (by norm_num)

lemma core_unique {x : ℂ} {k l} (hk : Core (x-lat k)) (hl : Core (x-lat l)) : k=l := by
  by_contra h
  have hx := hk.strict (v := 0) (by norm_num) (sub_ne_zero.mpr (Ne.symm h))
  have hy := hl.strict (v := 0) (by norm_num) (sub_ne_zero.mpr h)
  rw [add_zero,lat_sub,sub_sub_sub_cancel_right] at hx hy
  linarith

end Inaba13.Short
