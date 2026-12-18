import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_0_0 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41954 3 := .batch 41954 3 (by decide +kernel)
theorem mass47_0_3 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41969 3 := .batch 41969 3 (by decide +kernel)
theorem mass47_0_6 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41984 3 := .batch 41984 3 (by decide +kernel)
theorem mass47_0_9 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41999 3 := .batch 41999 3 (by decide +kernel)
theorem mass47_0_12 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42014 3 := .batch 42014 3 (by decide +kernel)
theorem mass47_0_15 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42029 3 := .batch 42029 3 (by decide +kernel)
theorem mass47_0_18 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42044 3 := .batch 42044 3 (by decide +kernel)
theorem mass47_0_21 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42059 3 := .batch 42059 3 (by decide +kernel)
theorem mass47_0_24 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42074 3 := .batch 42074 3 (by decide +kernel)
theorem mass47_0_27 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42089 3 := .batch 42089 3 (by decide +kernel)
theorem mass47_0_30 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42104 3 := .batch 42104 3 (by decide +kernel)
theorem mass47_0_33 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42119 3 := .batch 42119 3 (by decide +kernel)
theorem mass47_0_36 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42134 3 := .batch 42134 3 (by decide +kernel)
theorem mass47_0_39 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42149 3 := .batch 42149 3 (by decide +kernel)
theorem mass47_0_42 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42164 3 := .batch 42164 3 (by decide +kernel)
theorem mass47_0_45 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42179 3 := .batch 42179 3 (by decide +kernel)
theorem mass47_0 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41954 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_0_0 mass47_0_3) (MassTree.append mass47_0_6 mass47_0_9)) (MassTree.append (MassTree.append mass47_0_12 mass47_0_15) (MassTree.append mass47_0_18 mass47_0_21))) (MassTree.append (MassTree.append (MassTree.append mass47_0_24 mass47_0_27) (MassTree.append mass47_0_30 mass47_0_33)) (MassTree.append (MassTree.append mass47_0_36 mass47_0_39) (MassTree.append mass47_0_42 mass47_0_45))))
end Inaba13.Fast
