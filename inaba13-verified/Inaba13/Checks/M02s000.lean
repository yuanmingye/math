import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R162
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass2_0_0 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 486 38 := .batch 486 38 (by decide +kernel)
theorem mass2_0_38 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 524 38 := .batch 524 38 (by decide +kernel)
theorem mass2_0_76 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 562 38 := .batch 562 38 (by decide +kernel)
theorem mass2_0_114 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 600 38 := .batch 600 38 (by decide +kernel)
theorem mass2_0_152 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 638 38 := .batch 638 38 (by decide +kernel)
theorem mass2_0_190 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 676 38 := .batch 676 38 (by decide +kernel)
theorem mass2_0_228 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 714 16 := .batch 714 16 (by decide +kernel)
theorem mass2_0 : MassTree weights0 1216 1 rx162 ry162 324 3283578000 486 244 :=
  (MassTree.append (MassTree.append mass2_0_0 (MassTree.append mass2_0_38 mass2_0_76)) (MassTree.append (MassTree.append mass2_0_114 mass2_0_152) (MassTree.append mass2_0_190 mass2_0_228)))
end Inaba13.Fast
