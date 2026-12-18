import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_0_0 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38306 3 := .batch 38306 3 (by decide +kernel)
theorem mass45_0_3 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38321 3 := .batch 38321 3 (by decide +kernel)
theorem mass45_0_6 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38336 3 := .batch 38336 3 (by decide +kernel)
theorem mass45_0_9 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38351 3 := .batch 38351 3 (by decide +kernel)
theorem mass45_0_12 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38366 3 := .batch 38366 3 (by decide +kernel)
theorem mass45_0_15 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38381 3 := .batch 38381 3 (by decide +kernel)
theorem mass45_0_18 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38396 3 := .batch 38396 3 (by decide +kernel)
theorem mass45_0_21 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38411 3 := .batch 38411 3 (by decide +kernel)
theorem mass45_0_24 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38426 3 := .batch 38426 3 (by decide +kernel)
theorem mass45_0_27 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38441 3 := .batch 38441 3 (by decide +kernel)
theorem mass45_0_30 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38456 3 := .batch 38456 3 (by decide +kernel)
theorem mass45_0_33 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38471 3 := .batch 38471 3 (by decide +kernel)
theorem mass45_0_36 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38486 3 := .batch 38486 3 (by decide +kernel)
theorem mass45_0_39 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38501 3 := .batch 38501 3 (by decide +kernel)
theorem mass45_0_42 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38516 3 := .batch 38516 3 (by decide +kernel)
theorem mass45_0_45 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38531 3 := .batch 38531 3 (by decide +kernel)
theorem mass45_0_48 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38546 3 := .batch 38546 3 (by decide +kernel)
theorem mass45_0 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38306 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_0_0 mass45_0_3) (MassTree.append mass45_0_6 mass45_0_9)) (MassTree.append (MassTree.append mass45_0_12 mass45_0_15) (MassTree.append mass45_0_18 mass45_0_21))) (MassTree.append (MassTree.append (MassTree.append mass45_0_24 mass45_0_27) (MassTree.append mass45_0_30 mass45_0_33)) (MassTree.append (MassTree.append mass45_0_36 mass45_0_39) (MassTree.append mass45_0_42 (MassTree.append mass45_0_45 mass45_0_48)))))
end Inaba13.Fast
