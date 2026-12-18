import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1150
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass29_1_80 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9393 5 := .batch 9393 5 (by decide +kernel)
theorem mass29_1_85 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9408 5 := .batch 9408 5 (by decide +kernel)
theorem mass29_1_90 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9423 5 := .batch 9423 5 (by decide +kernel)
theorem mass29_1_95 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9438 5 := .batch 9438 5 (by decide +kernel)
theorem mass29_1_100 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9453 5 := .batch 9453 5 (by decide +kernel)
theorem mass29_1_105 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9468 5 := .batch 9468 5 (by decide +kernel)
theorem mass29_1_110 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9483 5 := .batch 9483 5 (by decide +kernel)
theorem mass29_1_115 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9498 5 := .batch 9498 5 (by decide +kernel)
theorem mass29_1_120 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9513 5 := .batch 9513 5 (by decide +kernel)
theorem mass29_1_125 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9528 5 := .batch 9528 5 (by decide +kernel)
theorem mass29_1_130 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9543 5 := .batch 9543 5 (by decide +kernel)
theorem mass29_1_135 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9558 5 := .batch 9558 5 (by decide +kernel)
theorem mass29_1_140 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9573 5 := .batch 9573 5 (by decide +kernel)
theorem mass29_1_145 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9588 5 := .batch 9588 5 (by decide +kernel)
theorem mass29_1_150 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9603 5 := .batch 9603 5 (by decide +kernel)
theorem mass29_1_155 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9618 5 := .batch 9618 5 (by decide +kernel)
theorem mass29_1 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9393 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass29_1_80 mass29_1_85) (MassTree.append mass29_1_90 mass29_1_95)) (MassTree.append (MassTree.append mass29_1_100 mass29_1_105) (MassTree.append mass29_1_110 mass29_1_115))) (MassTree.append (MassTree.append (MassTree.append mass29_1_120 mass29_1_125) (MassTree.append mass29_1_130 mass29_1_135)) (MassTree.append (MassTree.append mass29_1_140 mass29_1_145) (MassTree.append mass29_1_150 mass29_1_155))))
end Inaba13.Fast
