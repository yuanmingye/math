import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_1_48 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42194 3 := .batch 42194 3 (by decide +kernel)
theorem mass47_1_51 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42209 3 := .batch 42209 3 (by decide +kernel)
theorem mass47_1_54 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42224 3 := .batch 42224 3 (by decide +kernel)
theorem mass47_1_57 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42239 3 := .batch 42239 3 (by decide +kernel)
theorem mass47_1_60 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42254 3 := .batch 42254 3 (by decide +kernel)
theorem mass47_1_63 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42269 3 := .batch 42269 3 (by decide +kernel)
theorem mass47_1_66 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42284 3 := .batch 42284 3 (by decide +kernel)
theorem mass47_1_69 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42299 3 := .batch 42299 3 (by decide +kernel)
theorem mass47_1_72 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42314 3 := .batch 42314 3 (by decide +kernel)
theorem mass47_1_75 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42329 3 := .batch 42329 3 (by decide +kernel)
theorem mass47_1_78 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42344 3 := .batch 42344 3 (by decide +kernel)
theorem mass47_1_81 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42359 3 := .batch 42359 3 (by decide +kernel)
theorem mass47_1_84 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42374 3 := .batch 42374 3 (by decide +kernel)
theorem mass47_1_87 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42389 3 := .batch 42389 3 (by decide +kernel)
theorem mass47_1_90 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42404 3 := .batch 42404 3 (by decide +kernel)
theorem mass47_1_93 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42419 3 := .batch 42419 3 (by decide +kernel)
theorem mass47_1 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42194 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_1_48 mass47_1_51) (MassTree.append mass47_1_54 mass47_1_57)) (MassTree.append (MassTree.append mass47_1_60 mass47_1_63) (MassTree.append mass47_1_66 mass47_1_69))) (MassTree.append (MassTree.append (MassTree.append mass47_1_72 mass47_1_75) (MassTree.append mass47_1_78 mass47_1_81)) (MassTree.append (MassTree.append mass47_1_84 mass47_1_87) (MassTree.append mass47_1_90 mass47_1_93))))
end Inaba13.Fast
