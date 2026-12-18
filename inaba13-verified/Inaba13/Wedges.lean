import Inaba13.Lookup

noncomputable section
namespace Inaba13.Area
open Inaba13.Short
open MeasureTheory Finset
open scoped Classical ComplexConjugate

def axes : Finset ℂ := {A,B,C,-A,-B,-C}

lemma mem_axes {n : ℂ} : n ∈ axes ↔ Axis n := by simp [axes,Axis]

lemma ax_lat {n : ℂ} (hn : Axis n) : ∃ k, lat k = 2*n := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(1,0),by apply Complex.ext <;> norm_num [lat,chart,A]⟩
  · exact ⟨(0,1),by apply Complex.ext <;> norm_num [lat,chart,B]; ring⟩
  · exact ⟨(-1,1),by apply Complex.ext <;> norm_num [lat,chart,C]; ring⟩
  · exact ⟨(-1,0),by apply Complex.ext <;> norm_num [lat,chart,A]⟩
  · exact ⟨(0,-1),by apply Complex.ext <;> norm_num [lat,chart,B]; ring⟩
  · exact ⟨(1,-1),by apply Complex.ext <;> norm_num [lat,chart,C]; ring⟩

set_option linter.unusedSimpArgs false in
lemma adjacent {n} (hn : Axis n) (z : ℂ) :
    ∃ a b, Axis a ∧ Axis b ∧ 2*U a z = U n z - Real.sqrt 3*V n z ∧
                            2*U b z = U n z + Real.sqrt 3*V n z := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨(-C),B,by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C,Complex.neg_re,Complex.neg_im] <;> ring
  · refine ⟨A,C,by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C] <;> ring_nf <;> rw [rt] <;> ring
  · refine ⟨B,(-A),by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C,Complex.neg_re,Complex.neg_im] <;> ring_nf <;> rw [rt] <;> ring
  · refine ⟨C,(-B),by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C,Complex.neg_re,Complex.neg_im] <;> ring
  · refine ⟨(-A),(-C),by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C,Complex.neg_re,Complex.neg_im] <;> ring_nf <;> rw [rt] <;> ring
  · refine ⟨(-B),A,by simp [Axis],by simp [Axis],?_,?_⟩ <;>
      simp only [U,V,A,B,C,Complex.neg_re,Complex.neg_im] <;> ring_nf <;> rw [rt] <;> ring

def triangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc (-(p.1/Real.sqrt 3)) (p.1/Real.sqrt 3)}

lemma tri_meas : MeasurableSet triangle :=
  (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (f := fun p : ℝ × ℝ => -(p.1/Real.sqrt 3)) (by fun_prop)
      measurable_snd).inter (measurableSet_le (g := fun p => p.1/Real.sqrt 3)
        measurable_snd (by fun_prop)))

lemma tri_fin : volume triangle ≠ ⊤ := by
  have hs : triangle ⊆ Set.Icc 0 1 ×ˢ Set.Icc (-1:ℝ) 1 := by
    intro p hp
    have hh : 1 ≤ Real.sqrt 3 := by nlinarith [rt,Real.sqrt_nonneg 3]
    have hu : p.1/Real.sqrt 3 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [hp.1.2]
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
  exact (measure_mono hs |>.trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

lemma select {z : ℂ} (hz : gap z = ‖z‖) :
    ∃ n ∈ axes, (U n z,V n z) ∈ triangle ∧ ‖z‖ < 1.5 := by
  obtain ⟨n,hn,hmax⟩ := exists_max_image axes (fun n => U n z) ⟨A,by simp [axes]⟩
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := adjacent (mem_axes.mp hn) z
  have ha' := hmax a (mem_axes.mpr ha)
  have hb' := hmax b (mem_axes.mpr hb)
  obtain ⟨k,hk⟩ := ax_lat (mem_axes.mp hn)
  have ht := gap_le z k
  rw [hz,hk] at ht
  have hu : U n z ≤ 1 := by
    nlinarith [norm_nonneg z,sub_unit (mem_axes.mp hn).unit z]
  have hv : V n z ∈ Set.Icc (-(U n z/Real.sqrt 3)) (U n z/Real.sqrt 3) := by
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have hl : 0 ≤ U n z := by linarith
  refine ⟨n,hn,⟨⟨hl,hu⟩,hv⟩,?_⟩
  have hh : 1 ≤ Real.sqrt 3 := by nlinarith [rt,Real.sqrt_nonneg 3]
  have hw : U n z/Real.sqrt 3 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hv' : V n z ^ 2 ≤ 1 := by nlinarith [hv.1,hv.2]
  nlinarith [uv (mem_axes.mp hn).unit z]

def xy (n : ℂ) (p : ℝ × ℝ) := n * (⟨p.1,p.2⟩ : ℂ)

lemma xy_proj {n} (hn : ‖n‖ = 1) (z : ℂ) : xy n (U n z,V n z) = z := by
  have he := ns n
  rw [hn] at he
  apply Complex.ext <;> simp [xy,U,V]
  · linear_combination z.re * he.symm
  · linear_combination z.im * he.symm

def localCost (n c : ℂ) (δ : ℝ) (p : ℝ × ℝ) := envelope (xy n p) c δ + 1
def piece (n c : ℂ) (δ : ℝ) := triangle.indicator (localCost n c δ)
def tile (c : ℂ) (δ : ℝ) (z : ℂ) := ∑ n ∈ axes, piece n c δ (U n z,V n z)

lemma piece_nn (n c : ℂ) (δ : ℝ) (p) : 0 ≤ piece n c δ p := by
  apply Set.indicator_nonneg _ _
  intro q _
  unfold localCost envelope; split_ifs <;> norm_num

lemma tile_nn (c : ℂ) (δ : ℝ) (z) : 0 ≤ tile c δ z := sum_nonneg fun _ _ => piece_nn ..

lemma tile_bound {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (c : ℂ) (δ : ℝ) :
    envelope (chart a b) c δ + 1 ≤ ∑ k ∈ corners, tile c δ (chart a b - lat k) := by
  obtain ⟨k,hk⟩ := nearest (chart a b)
  obtain ⟨n,hn,ht,hs⟩ := select ((gap_shift (chart a b) k).symm.trans hk)
  apply le_trans _ (single_le_sum (f := fun l => tile c δ (chart a b - lat l))
    (fun _ _ => tile_nn ..) (corner_mem ha hb hs))
  apply le_trans _ (single_le_sum (f := fun m => piece m c δ (U m (chart a b - lat k),
    V m (chart a b - lat k))) (fun _ _ => piece_nn ..) hn)
  change _ ≤ piece n c δ (U n (chart a b-lat k),V n (chart a b-lat k))
  unfold piece
  rw [Set.indicator_of_mem ht,localCost,xy_proj (mem_axes.mp hn).unit]
  simpa using (envelope_add (chart a b-lat k) c δ k).le

end Inaba13.Area
