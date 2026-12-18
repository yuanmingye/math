import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_3_255 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4754 5 := .batch 4754 5 (by decide +kernel)
theorem mass15_3_260 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4759 5 := .batch 4759 5 (by decide +kernel)
theorem mass15_3_265 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4764 5 := .batch 4764 5 (by decide +kernel)
theorem mass15_3_270 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4769 5 := .batch 4769 5 (by decide +kernel)
theorem mass15_3_275 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4774 5 := .batch 4774 5 (by decide +kernel)
theorem mass15_3_280 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4779 5 := .batch 4779 5 (by decide +kernel)
theorem mass15_3_285 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4784 5 := .batch 4784 5 (by decide +kernel)
theorem mass15_3_290 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4789 5 := .batch 4789 5 (by decide +kernel)
theorem mass15_3_295 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4794 5 := .batch 4794 5 (by decide +kernel)
theorem mass15_3_300 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4799 5 := .batch 4799 5 (by decide +kernel)
theorem mass15_3_305 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4804 5 := .batch 4804 5 (by decide +kernel)
theorem mass15_3_310 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4809 5 := .batch 4809 5 (by decide +kernel)
theorem mass15_3_315 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4814 5 := .batch 4814 5 (by decide +kernel)
theorem mass15_3_320 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4819 5 := .batch 4819 5 (by decide +kernel)
theorem mass15_3_325 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4824 5 := .batch 4824 5 (by decide +kernel)
theorem mass15_3_330 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4829 5 := .batch 4829 5 (by decide +kernel)
theorem mass15_3_335 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4834 5 := .batch 4834 5 (by decide +kernel)
theorem mass15_3 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4754 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass15_3_255 mass15_3_260) (MassTree.append mass15_3_265 mass15_3_270)) (MassTree.append (MassTree.append mass15_3_275 mass15_3_280) (MassTree.append mass15_3_285 mass15_3_290))) (MassTree.append (MassTree.append (MassTree.append mass15_3_295 mass15_3_300) (MassTree.append mass15_3_305 mass15_3_310)) (MassTree.append (MassTree.append mass15_3_315 mass15_3_320) (MassTree.append mass15_3_325 (MassTree.append mass15_3_330 mass15_3_335)))))
end Inaba13.Fast
