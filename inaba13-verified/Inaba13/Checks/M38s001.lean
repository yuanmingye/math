import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1219
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass38_1_75 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25913 5 := .batch 25913 5 (by decide +kernel)
theorem mass38_1_80 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25938 5 := .batch 25938 5 (by decide +kernel)
theorem mass38_1_85 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25963 5 := .batch 25963 5 (by decide +kernel)
theorem mass38_1_90 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25988 5 := .batch 25988 5 (by decide +kernel)
theorem mass38_1_95 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26013 5 := .batch 26013 5 (by decide +kernel)
theorem mass38_1_100 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26038 5 := .batch 26038 5 (by decide +kernel)
theorem mass38_1_105 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26063 5 := .batch 26063 5 (by decide +kernel)
theorem mass38_1_110 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26088 5 := .batch 26088 5 (by decide +kernel)
theorem mass38_1_115 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26113 5 := .batch 26113 5 (by decide +kernel)
theorem mass38_1_120 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26138 5 := .batch 26138 5 (by decide +kernel)
theorem mass38_1_125 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26163 5 := .batch 26163 5 (by decide +kernel)
theorem mass38_1_130 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26188 5 := .batch 26188 5 (by decide +kernel)
theorem mass38_1_135 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26213 5 := .batch 26213 5 (by decide +kernel)
theorem mass38_1_140 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26238 5 := .batch 26238 5 (by decide +kernel)
theorem mass38_1_145 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 26263 5 := .batch 26263 5 (by decide +kernel)
theorem mass38_1 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25913 75 :=
  (MassTree.append (MassTree.append (MassTree.append mass38_1_75 (MassTree.append mass38_1_80 mass38_1_85)) (MassTree.append (MassTree.append mass38_1_90 mass38_1_95) (MassTree.append mass38_1_100 mass38_1_105))) (MassTree.append (MassTree.append (MassTree.append mass38_1_110 mass38_1_115) (MassTree.append mass38_1_120 mass38_1_125)) (MassTree.append (MassTree.append mass38_1_130 mass38_1_135) (MassTree.append mass38_1_140 mass38_1_145))))
end Inaba13.Fast
