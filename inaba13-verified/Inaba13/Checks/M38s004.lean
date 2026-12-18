import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1219
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass38_4_300 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27038 5 := .batch 27038 5 (by decide +kernel)
theorem mass38_4_305 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27063 5 := .batch 27063 5 (by decide +kernel)
theorem mass38_4_310 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27088 5 := .batch 27088 5 (by decide +kernel)
theorem mass38_4_315 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27113 5 := .batch 27113 5 (by decide +kernel)
theorem mass38_4_320 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27138 5 := .batch 27138 5 (by decide +kernel)
theorem mass38_4_325 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27163 5 := .batch 27163 5 (by decide +kernel)
theorem mass38_4_330 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27188 5 := .batch 27188 5 (by decide +kernel)
theorem mass38_4_335 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27213 5 := .batch 27213 5 (by decide +kernel)
theorem mass38_4_340 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27238 5 := .batch 27238 5 (by decide +kernel)
theorem mass38_4_345 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27263 5 := .batch 27263 5 (by decide +kernel)
theorem mass38_4_350 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27288 5 := .batch 27288 5 (by decide +kernel)
theorem mass38_4_355 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27313 5 := .batch 27313 5 (by decide +kernel)
theorem mass38_4_360 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27338 5 := .batch 27338 5 (by decide +kernel)
theorem mass38_4 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 27038 65 :=
  (MassTree.append (MassTree.append (MassTree.append mass38_4_300 (MassTree.append mass38_4_305 mass38_4_310)) (MassTree.append mass38_4_315 (MassTree.append mass38_4_320 mass38_4_325))) (MassTree.append (MassTree.append mass38_4_330 (MassTree.append mass38_4_335 mass38_4_340)) (MassTree.append (MassTree.append mass38_4_345 mass38_4_350) (MassTree.append mass38_4_355 mass38_4_360))))
end Inaba13.Fast
