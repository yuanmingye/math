import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_1_85 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4584 5 := .batch 4584 5 (by decide +kernel)
theorem mass15_1_90 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4589 5 := .batch 4589 5 (by decide +kernel)
theorem mass15_1_95 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4594 5 := .batch 4594 5 (by decide +kernel)
theorem mass15_1_100 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4599 5 := .batch 4599 5 (by decide +kernel)
theorem mass15_1_105 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4604 5 := .batch 4604 5 (by decide +kernel)
theorem mass15_1_110 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4609 5 := .batch 4609 5 (by decide +kernel)
theorem mass15_1_115 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4614 5 := .batch 4614 5 (by decide +kernel)
theorem mass15_1_120 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4619 5 := .batch 4619 5 (by decide +kernel)
theorem mass15_1_125 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4624 5 := .batch 4624 5 (by decide +kernel)
theorem mass15_1_130 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4629 5 := .batch 4629 5 (by decide +kernel)
theorem mass15_1_135 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4634 5 := .batch 4634 5 (by decide +kernel)
theorem mass15_1_140 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4639 5 := .batch 4639 5 (by decide +kernel)
theorem mass15_1_145 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4644 5 := .batch 4644 5 (by decide +kernel)
theorem mass15_1_150 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4649 5 := .batch 4649 5 (by decide +kernel)
theorem mass15_1_155 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4654 5 := .batch 4654 5 (by decide +kernel)
theorem mass15_1_160 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4659 5 := .batch 4659 5 (by decide +kernel)
theorem mass15_1_165 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4664 5 := .batch 4664 5 (by decide +kernel)
theorem mass15_1 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4584 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass15_1_85 mass15_1_90) (MassTree.append mass15_1_95 mass15_1_100)) (MassTree.append (MassTree.append mass15_1_105 mass15_1_110) (MassTree.append mass15_1_115 mass15_1_120))) (MassTree.append (MassTree.append (MassTree.append mass15_1_125 mass15_1_130) (MassTree.append mass15_1_135 mass15_1_140)) (MassTree.append (MassTree.append mass15_1_145 mass15_1_150) (MassTree.append mass15_1_155 (MassTree.append mass15_1_160 mass15_1_165)))))
end Inaba13.Fast
