import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_0_0 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9153 5 := .batch 9153 5 (by decide +kernel)
theorem mass29_0_5 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9168 5 := .batch 9168 5 (by decide +kernel)
theorem mass29_0_10 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9183 5 := .batch 9183 5 (by decide +kernel)
theorem mass29_0_15 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9198 5 := .batch 9198 5 (by decide +kernel)
theorem mass29_0_20 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9213 5 := .batch 9213 5 (by decide +kernel)
theorem mass29_0_25 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9228 5 := .batch 9228 5 (by decide +kernel)
theorem mass29_0_30 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9243 5 := .batch 9243 5 (by decide +kernel)
theorem mass29_0_35 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9258 5 := .batch 9258 5 (by decide +kernel)
theorem mass29_0_40 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9273 5 := .batch 9273 5 (by decide +kernel)
theorem mass29_0_45 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9288 5 := .batch 9288 5 (by decide +kernel)
theorem mass29_0_50 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9303 5 := .batch 9303 5 (by decide +kernel)
theorem mass29_0_55 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9318 5 := .batch 9318 5 (by decide +kernel)
theorem mass29_0_60 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9333 5 := .batch 9333 5 (by decide +kernel)
theorem mass29_0_65 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9348 5 := .batch 9348 5 (by decide +kernel)
theorem mass29_0_70 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9363 5 := .batch 9363 5 (by decide +kernel)
theorem mass29_0_75 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9378 5 := .batch 9378 5 (by decide +kernel)
theorem mass29_0 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9153 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass29_0_0 mass29_0_5) (MassTree.append mass29_0_10 mass29_0_15)) (MassTree.append (MassTree.append mass29_0_20 mass29_0_25) (MassTree.append mass29_0_30 mass29_0_35))) (MassTree.append (MassTree.append (MassTree.append mass29_0_40 mass29_0_45) (MassTree.append mass29_0_50 mass29_0_55)) (MassTree.append (MassTree.append mass29_0_60 mass29_0_65) (MassTree.append mass29_0_70 mass29_0_75))))
end Inaba13.Fast
