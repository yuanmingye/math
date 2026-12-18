import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_0_0 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4499 5 := .batch 4499 5 (by decide +kernel)
theorem mass15_0_5 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4504 5 := .batch 4504 5 (by decide +kernel)
theorem mass15_0_10 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4509 5 := .batch 4509 5 (by decide +kernel)
theorem mass15_0_15 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4514 5 := .batch 4514 5 (by decide +kernel)
theorem mass15_0_20 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4519 5 := .batch 4519 5 (by decide +kernel)
theorem mass15_0_25 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4524 5 := .batch 4524 5 (by decide +kernel)
theorem mass15_0_30 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4529 5 := .batch 4529 5 (by decide +kernel)
theorem mass15_0_35 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4534 5 := .batch 4534 5 (by decide +kernel)
theorem mass15_0_40 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4539 5 := .batch 4539 5 (by decide +kernel)
theorem mass15_0_45 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4544 5 := .batch 4544 5 (by decide +kernel)
theorem mass15_0_50 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4549 5 := .batch 4549 5 (by decide +kernel)
theorem mass15_0_55 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4554 5 := .batch 4554 5 (by decide +kernel)
theorem mass15_0_60 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4559 5 := .batch 4559 5 (by decide +kernel)
theorem mass15_0_65 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4564 5 := .batch 4564 5 (by decide +kernel)
theorem mass15_0_70 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4569 5 := .batch 4569 5 (by decide +kernel)
theorem mass15_0_75 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4574 5 := .batch 4574 5 (by decide +kernel)
theorem mass15_0_80 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4579 5 := .batch 4579 5 (by decide +kernel)
theorem mass15_0 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4499 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass15_0_0 mass15_0_5) (MassTree.append mass15_0_10 mass15_0_15)) (MassTree.append (MassTree.append mass15_0_20 mass15_0_25) (MassTree.append mass15_0_30 mass15_0_35))) (MassTree.append (MassTree.append (MassTree.append mass15_0_40 mass15_0_45) (MassTree.append mass15_0_50 mass15_0_55)) (MassTree.append (MassTree.append mass15_0_60 mass15_0_65) (MassTree.append mass15_0_70 (MassTree.append mass15_0_75 mass15_0_80)))))
end Inaba13.Fast
