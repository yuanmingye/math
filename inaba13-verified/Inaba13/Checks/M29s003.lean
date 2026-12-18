import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_3_240 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9873 5 := .batch 9873 5 (by decide +kernel)
theorem mass29_3_245 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9888 5 := .batch 9888 5 (by decide +kernel)
theorem mass29_3_250 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9903 5 := .batch 9903 5 (by decide +kernel)
theorem mass29_3_255 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9918 5 := .batch 9918 5 (by decide +kernel)
theorem mass29_3_260 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9933 5 := .batch 9933 5 (by decide +kernel)
theorem mass29_3_265 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9948 5 := .batch 9948 5 (by decide +kernel)
theorem mass29_3_270 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9963 5 := .batch 9963 5 (by decide +kernel)
theorem mass29_3_275 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9978 5 := .batch 9978 5 (by decide +kernel)
theorem mass29_3_280 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9993 5 := .batch 9993 5 (by decide +kernel)
theorem mass29_3_285 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10008 5 := .batch 10008 5 (by decide +kernel)
theorem mass29_3_290 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10023 5 := .batch 10023 5 (by decide +kernel)
theorem mass29_3_295 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10038 5 := .batch 10038 5 (by decide +kernel)
theorem mass29_3_300 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10053 5 := .batch 10053 5 (by decide +kernel)
theorem mass29_3_305 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10068 5 := .batch 10068 5 (by decide +kernel)
theorem mass29_3_310 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10083 5 := .batch 10083 5 (by decide +kernel)
theorem mass29_3_315 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 10098 5 := .batch 10098 5 (by decide +kernel)
theorem mass29_3 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9873 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass29_3_240 mass29_3_245) (MassTree.append mass29_3_250 mass29_3_255)) (MassTree.append (MassTree.append mass29_3_260 mass29_3_265) (MassTree.append mass29_3_270 mass29_3_275))) (MassTree.append (MassTree.append (MassTree.append mass29_3_280 mass29_3_285) (MassTree.append mass29_3_290 mass29_3_295)) (MassTree.append (MassTree.append mass29_3_300 mass29_3_305) (MassTree.append mass29_3_310 mass29_3_315))))
end Inaba13.Fast
