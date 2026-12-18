import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1626
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass43_2_114 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35228 3 := .batch 35228 3 (by decide +kernel)
theorem mass43_2_117 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35243 3 := .batch 35243 3 (by decide +kernel)
theorem mass43_2_120 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35258 3 := .batch 35258 3 (by decide +kernel)
theorem mass43_2_123 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35273 3 := .batch 35273 3 (by decide +kernel)
theorem mass43_2_126 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35288 3 := .batch 35288 3 (by decide +kernel)
theorem mass43_2_129 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35303 3 := .batch 35303 3 (by decide +kernel)
theorem mass43_2_132 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35318 3 := .batch 35318 3 (by decide +kernel)
theorem mass43_2_135 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35333 3 := .batch 35333 3 (by decide +kernel)
theorem mass43_2_138 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35348 3 := .batch 35348 3 (by decide +kernel)
theorem mass43_2_141 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35363 3 := .batch 35363 3 (by decide +kernel)
theorem mass43_2_144 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35378 3 := .batch 35378 3 (by decide +kernel)
theorem mass43_2_147 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35393 3 := .batch 35393 3 (by decide +kernel)
theorem mass43_2_150 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35408 3 := .batch 35408 3 (by decide +kernel)
theorem mass43_2_153 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35423 3 := .batch 35423 3 (by decide +kernel)
theorem mass43_2_156 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35438 3 := .batch 35438 3 (by decide +kernel)
theorem mass43_2_159 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35453 3 := .batch 35453 3 (by decide +kernel)
theorem mass43_2_162 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35468 3 := .batch 35468 3 (by decide +kernel)
theorem mass43_2_165 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35483 3 := .batch 35483 3 (by decide +kernel)
theorem mass43_2_168 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35498 3 := .batch 35498 3 (by decide +kernel)
theorem mass43_2 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 35228 57 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass43_2_114 mass43_2_117) (MassTree.append mass43_2_120 mass43_2_123)) (MassTree.append (MassTree.append mass43_2_126 mass43_2_129) (MassTree.append mass43_2_132 (MassTree.append mass43_2_135 mass43_2_138)))) (MassTree.append (MassTree.append (MassTree.append mass43_2_141 mass43_2_144) (MassTree.append mass43_2_147 (MassTree.append mass43_2_150 mass43_2_153))) (MassTree.append (MassTree.append mass43_2_156 mass43_2_159) (MassTree.append mass43_2_162 (MassTree.append mass43_2_165 mass43_2_168)))))
end Inaba13.Fast
