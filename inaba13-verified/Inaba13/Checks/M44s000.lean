import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_0_0 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36482 3 := .batch 36482 3 (by decide +kernel)
theorem mass44_0_3 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36497 3 := .batch 36497 3 (by decide +kernel)
theorem mass44_0_6 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36512 3 := .batch 36512 3 (by decide +kernel)
theorem mass44_0_9 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36527 3 := .batch 36527 3 (by decide +kernel)
theorem mass44_0_12 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36542 3 := .batch 36542 3 (by decide +kernel)
theorem mass44_0_15 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36557 3 := .batch 36557 3 (by decide +kernel)
theorem mass44_0_18 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36572 3 := .batch 36572 3 (by decide +kernel)
theorem mass44_0_21 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36587 3 := .batch 36587 3 (by decide +kernel)
theorem mass44_0_24 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36602 3 := .batch 36602 3 (by decide +kernel)
theorem mass44_0_27 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36617 3 := .batch 36617 3 (by decide +kernel)
theorem mass44_0_30 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36632 3 := .batch 36632 3 (by decide +kernel)
theorem mass44_0_33 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36647 3 := .batch 36647 3 (by decide +kernel)
theorem mass44_0_36 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36662 3 := .batch 36662 3 (by decide +kernel)
theorem mass44_0_39 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36677 3 := .batch 36677 3 (by decide +kernel)
theorem mass44_0_42 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36692 3 := .batch 36692 3 (by decide +kernel)
theorem mass44_0_45 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36707 3 := .batch 36707 3 (by decide +kernel)
theorem mass44_0_48 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36722 3 := .batch 36722 3 (by decide +kernel)
theorem mass44_0_51 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36737 3 := .batch 36737 3 (by decide +kernel)
theorem mass44_0 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36482 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_0_0 mass44_0_3) (MassTree.append mass44_0_6 mass44_0_9)) (MassTree.append (MassTree.append mass44_0_12 mass44_0_15) (MassTree.append mass44_0_18 (MassTree.append mass44_0_21 mass44_0_24)))) (MassTree.append (MassTree.append (MassTree.append mass44_0_27 mass44_0_30) (MassTree.append mass44_0_33 mass44_0_36)) (MassTree.append (MassTree.append mass44_0_39 mass44_0_42) (MassTree.append mass44_0_45 (MassTree.append mass44_0_48 mass44_0_51)))))
end Inaba13.Fast
