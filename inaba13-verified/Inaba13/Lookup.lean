import Inaba13.Canonical
import Inaba13.ShortRings

noncomputable section
namespace Inaba13.Fixed
open MeasureTheory Finset
open scoped Classical ComplexConjugate

/-- A single copy of each visited entry suffices. -/
def Used (L p Q : ℕ) (w : ℤ × ℤ) : Prop :=
  ∃ q, p ≤ q ∧ q < Q ∧ ∃ i, i < 2*Q ∧ rep L (location Q q i) = w

def EntryBounds (L p Q : ℕ) (w : ℤ × ℤ → ℤ) : Prop :=
  ∀ k, Wedge L k → Used L p Q k → value L k.1 k.2 ≤ (w k:ℝ)/10000000

def rowSum (L Q q : ℕ) (w : ℤ × ℤ → ℤ) : ℤ :=
  ∑ i ∈ range (2*Q), w (rep L (location Q q i))

def SumBounds (L p Q m : ℕ) (w : ℤ × ℤ → ℤ) : Prop :=
  ∀ q, p ≤ q → q < Q → rowSum L Q q w ≤ 2*(Q:ℤ)*m

def Row (L p Q m : ℕ) : Prop :=
  ∃ w, EntryBounds L p Q w ∧ SumBounds L p Q m w

lemma Row.ring {L p Q m : ℕ} (h : Row L p Q m) (hL : 0 < L) (hu : Q ≤ 100000) :
    RingBounds L p Q m := by
  obtain ⟨w,hw,hs⟩ := h
  apply certify_sector hL (location Q) (fun q i => w (rep L (location Q q i))) _ _ hs
  · exact fun q _ hq i hi => sample_snaps hL (lt_of_lt_of_le hq hu) hi
  · intro q hp hq i hi
    obtain ⟨hh,he⟩ := rep_ok hL (location Q q i)
    have hb := hw _ hh ⟨q,hp,hq,i,hi,rfl⟩
    rw [he] at hb
    exact hb

/-- Sufficient remaining obligations for a certificate based on integer tables. -/
def Checks : Prop :=
  Row 16384 128 512 0 ∧
  Row 4096 128 256 84690 ∧
  Row 2048 128 4032 127923 ∧
  Row 8192 16128 16640 192696 ∧
  Row 2048 4160 98304 114672

theorem table_of_checks (h : Checks) : TableBounds := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact table_iff_remaining.mpr
    ⟨a.ring (by decide) (by decide),b.ring (by decide) (by decide),
     c.ring (by decide) (by decide),d.ring (by decide) (by decide),
     e.ring (by decide) (by decide)⟩

end Inaba13.Fixed
