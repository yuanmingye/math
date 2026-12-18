import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_7_336 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43634 3 := .batch 43634 3 (by decide +kernel)
theorem mass47_7_339 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43649 3 := .batch 43649 3 (by decide +kernel)
theorem mass47_7_342 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43664 3 := .batch 43664 3 (by decide +kernel)
theorem mass47_7_345 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43679 3 := .batch 43679 3 (by decide +kernel)
theorem mass47_7_348 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43694 3 := .batch 43694 3 (by decide +kernel)
theorem mass47_7_351 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43709 3 := .batch 43709 3 (by decide +kernel)
theorem mass47_7_354 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43724 3 := .batch 43724 3 (by decide +kernel)
theorem mass47_7_357 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43739 3 := .batch 43739 3 (by decide +kernel)
theorem mass47_7_360 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43754 3 := .batch 43754 3 (by decide +kernel)
theorem mass47_7_363 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43769 2 := .batch 43769 2 (by decide +kernel)
theorem mass47_7 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43634 29 :=
  (MassTree.append (MassTree.append (MassTree.append mass47_7_336 mass47_7_339) (MassTree.append mass47_7_342 (MassTree.append mass47_7_345 mass47_7_348))) (MassTree.append (MassTree.append mass47_7_351 mass47_7_354) (MassTree.append mass47_7_357 (MassTree.append mass47_7_360 mass47_7_363))))
end Inaba13.Fast
