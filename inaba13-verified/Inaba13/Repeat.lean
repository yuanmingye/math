import Inaba13.RepairCover

/-! Repeating the continuous experiment. Independence is required only
between entire trials, not between the miss events of individual points. -/
noncomputable section
namespace Inaba13.Repeat
open MeasureTheory Groups

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def iid (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
instance prob (n : ℕ) : IsProbabilityMeasure (iid μ n) := by unfold iid; infer_instance

def hit (E : Set X) (n : ℕ) := {u : Fin n → X | ∃ i, u i ∈ E}

lemma hit_meas {E : Set X} (he : MeasurableSet E) (n : ℕ) : MeasurableSet (hit E n) := by
  unfold hit
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i he

lemma complement {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {s : Set Y} (h : MeasurableSet s) : ν.real sᶜ = 1 - ν.real s := by
  rw [measureReal_compl h]
  simp [Measure.real]

theorem probability {E : Set X} (he : MeasurableSet E) (n : ℕ) :
    (iid μ n).real (hit E n) = 1 - (1 - μ.real E)^n := by
  have h : (hit E n)ᶜ = Set.univ.pi (fun _ : Fin n => Eᶜ) := by
    ext u
    simp [hit, Set.mem_pi]
  have eq : (iid μ n).real (hit E n)ᶜ = (μ.real Eᶜ)^n := by
    rw [h,iid,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
    simp [Measure.real]
  rw [complement _ (hit_meas he n),complement _ he] at eq
  linarith

theorem bound {E : Set X} (he : MeasurableSet E) (hp : 0.0029574 < μ.real E)
    (n : ℕ) (hn : 0 < n) : 1 - 0.9970426^n < (iid μ n).real (hit E n) := by
  rw [probability μ he]
  apply sub_lt_sub_left
  exact pow_lt_pow_left₀ (by linarith : 1 - μ.real E < 0.9970426)
    (by rw [← complement μ he]; exact measureReal_nonneg) hn.ne'

lemma block64 : (0.9970426:ℝ)^64 ≤ 0.82734 := by norm_num

lemma tail4096 : (0.9970426:ℝ)^4096 < 0.0000054 := by
  rw [show (4096:ℕ) = 64*64 by decide, pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) block64 64) (by norm_num)

variable (B : Finset (Finset ℂ))

def draw := uniform.prod (shifts B)
instance draw_prob : IsProbabilityMeasure (draw B) := by unfold draw; infer_instance

def good := Test.allPass B Repair.attempt (fun _ => @id ℝ)

theorem good_meas : MeasurableSet (good B) :=
  Test.allPass_meas Repair.attempt Repair.attempt_meas (fun _ => MeasurePreserving.id uniform)

theorem many (est : Wide.Estimate) (s : Finset ℂ) (hs : s.card ≤ 13) :
    ∃ B, ∃ p : Plan (Repair.shrink s) B,
      (∀ n : ℕ, 0 < n → 1 - 0.9970426^n < (iid (draw B) n).real (hit (good B) n)) ∧
      0.9999946 < (iid (draw B) 4096).real (hit (good B) 4096) ∧
      ∀ n (u : Fin n → ℝ × (B → Shift)), u ∈ hit (good B) n →
        ∃ i : Fin n, ∃ v : B → Shift,
          (∀ j, Repair.Corrected j.val (u i).1 ((u i).2 j) (v j)) ∧
          Repair.Clear s (Repair.expand (centres p (fun _ => id) ((u i).1,v))) := by
  obtain ⟨B,p,hq,hc⟩ := Repair.sampler est s hs
  have hb := bound (draw B) (good_meas B) hq
  refine ⟨B,p,hb,lt_trans ?_ (hb 4096 (by decide)),?_⟩
  · rw [lt_sub_comm]
    exact lt_of_lt_of_le tail4096 (by norm_num)
  · rintro n u ⟨i,hi⟩
    exact ⟨i,hc (u i) hi⟩

end Inaba13.Repeat
