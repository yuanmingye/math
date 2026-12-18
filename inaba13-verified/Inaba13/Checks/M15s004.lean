import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_4_340 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4839 5 := .batch 4839 5 (by decide +kernel)
theorem mass15_4_345 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4844 5 := .batch 4844 5 (by decide +kernel)
theorem mass15_4_350 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4849 5 := .batch 4849 5 (by decide +kernel)
theorem mass15_4_355 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4854 5 := .batch 4854 5 (by decide +kernel)
theorem mass15_4_360 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4859 5 := .batch 4859 5 (by decide +kernel)
theorem mass15_4_365 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4864 5 := .batch 4864 5 (by decide +kernel)
theorem mass15_4_370 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4869 5 := .batch 4869 5 (by decide +kernel)
theorem mass15_4_375 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4874 5 := .batch 4874 5 (by decide +kernel)
theorem mass15_4_380 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4879 5 := .batch 4879 5 (by decide +kernel)
theorem mass15_4_385 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4884 5 := .batch 4884 5 (by decide +kernel)
theorem mass15_4_390 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4889 5 := .batch 4889 5 (by decide +kernel)
theorem mass15_4_395 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4894 5 := .batch 4894 5 (by decide +kernel)
theorem mass15_4_400 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4899 5 := .batch 4899 5 (by decide +kernel)
theorem mass15_4_405 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4904 5 := .batch 4904 5 (by decide +kernel)
theorem mass15_4_410 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4909 5 := .batch 4909 5 (by decide +kernel)
theorem mass15_4_415 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4914 5 := .batch 4914 5 (by decide +kernel)
theorem mass15_4_420 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4919 5 := .batch 4919 5 (by decide +kernel)
theorem mass15_4 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4839 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass15_4_340 mass15_4_345) (MassTree.append mass15_4_350 mass15_4_355)) (MassTree.append (MassTree.append mass15_4_360 mass15_4_365) (MassTree.append mass15_4_370 mass15_4_375))) (MassTree.append (MassTree.append (MassTree.append mass15_4_380 mass15_4_385) (MassTree.append mass15_4_390 mass15_4_395)) (MassTree.append (MassTree.append mass15_4_400 mass15_4_405) (MassTree.append mass15_4_410 (MassTree.append mass15_4_415 mass15_4_420)))))
end Inaba13.Fast
