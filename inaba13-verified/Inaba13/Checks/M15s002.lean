import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R1093
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass15_2_170 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4669 5 := .batch 4669 5 (by decide +kernel)
theorem mass15_2_175 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4674 5 := .batch 4674 5 (by decide +kernel)
theorem mass15_2_180 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4679 5 := .batch 4679 5 (by decide +kernel)
theorem mass15_2_185 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4684 5 := .batch 4684 5 (by decide +kernel)
theorem mass15_2_190 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4689 5 := .batch 4689 5 (by decide +kernel)
theorem mass15_2_195 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4694 5 := .batch 4694 5 (by decide +kernel)
theorem mass15_2_200 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4699 5 := .batch 4699 5 (by decide +kernel)
theorem mass15_2_205 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4704 5 := .batch 4704 5 (by decide +kernel)
theorem mass15_2_210 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4709 5 := .batch 4709 5 (by decide +kernel)
theorem mass15_2_215 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4714 5 := .batch 4714 5 (by decide +kernel)
theorem mass15_2_220 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4719 5 := .batch 4719 5 (by decide +kernel)
theorem mass15_2_225 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4724 5 := .batch 4724 5 (by decide +kernel)
theorem mass15_2_230 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4729 5 := .batch 4729 5 (by decide +kernel)
theorem mass15_2_235 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4734 5 := .batch 4734 5 (by decide +kernel)
theorem mass15_2_240 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4739 5 := .batch 4739 5 (by decide +kernel)
theorem mass15_2_245 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4744 5 := .batch 4744 5 (by decide +kernel)
theorem mass15_2_250 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4749 5 := .batch 4749 5 (by decide +kernel)
theorem mass15_2 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4669 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass15_2_170 mass15_2_175) (MassTree.append mass15_2_180 mass15_2_185)) (MassTree.append (MassTree.append mass15_2_190 mass15_2_195) (MassTree.append mass15_2_200 mass15_2_205))) (MassTree.append (MassTree.append (MassTree.append mass15_2_210 mass15_2_215) (MassTree.append mass15_2_220 mass15_2_225)) (MassTree.append (MassTree.append mass15_2_230 mass15_2_235) (MassTree.append mass15_2_240 (MassTree.append mass15_2_245 mass15_2_250)))))
end Inaba13.Fast
