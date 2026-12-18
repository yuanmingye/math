import Inaba13.IntSpec

/-! A particular finite instance. This file does not use the universal
13-point theorem. Input numerators are divided by d; centre numerators
are divided by 100000000. -/
namespace Instance
open Inaba13.Witness

def d : ℤ := 10
def p (i : Fin 13) : Point :=
  (#v[(0, 0),
   (20, 0),
   (10, 17),
   (-10, 17),
   (-20, 0),
   (-10, -17),
   (10, -17),
   (30, 17),
   (40, 0),
   (30, -17),
   (20, -34),
   (0, -34),
   (-20, -34)] : Vector Point 13)[i]
def c (i : Fin 13) : Point :=
  (#v[(-78662757, -51237399),
   (267571738, -62268569),
   (104007764, 243094884),
   (-72293908, 148661179),
   (-248595579, 54227475),
   (-85031606, -251135978),
   (91270066, -156702274),
   (273940587, 137630009),
   (443873410, 32165135),
   (261202889, -262167148),
   (261202889, -262167148),
   (84901217, -356600852),
   (-261333278, -345569682)] : Vector Point 13)[i]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem checked : check d p c = true := by decide +kernel

theorem disk_count : (Finset.univ.image c).card = 12 := by decide +kernel

theorem quantitative : Geometry (decode d ∘ p) c :=
  (check_iff.mp checked).2

theorem covered :
    ∃ C : Finset ℂ, C.card ≤ 12 ∧
      (C : Set ℂ).PairwiseDisjoint (fun z => Metric.closedBall z 1) ∧
      ∀ i, ∃ z ∈ C, dist (decode d (p i)) z < 1 := by
  obtain ⟨C,hc,hd,hp⟩ := counted checked
  exact ⟨C,hc.trans disk_count.le,hd,hp⟩

#print axioms checked
#print axioms disk_count
#print axioms covered
end Instance
