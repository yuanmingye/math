import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_2_180 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4192 6 := .batch 4192 6 (by decide +kernel)
theorem mass14_2_186 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4198 6 := .batch 4198 6 (by decide +kernel)
theorem mass14_2_192 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4204 6 := .batch 4204 6 (by decide +kernel)
theorem mass14_2_198 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4210 6 := .batch 4210 6 (by decide +kernel)
theorem mass14_2_204 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4216 6 := .batch 4216 6 (by decide +kernel)
theorem mass14_2_210 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4222 6 := .batch 4222 6 (by decide +kernel)
theorem mass14_2_216 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4228 6 := .batch 4228 6 (by decide +kernel)
theorem mass14_2_222 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4234 6 := .batch 4234 6 (by decide +kernel)
theorem mass14_2_228 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4240 6 := .batch 4240 6 (by decide +kernel)
theorem mass14_2_234 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4246 6 := .batch 4246 6 (by decide +kernel)
theorem mass14_2_240 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4252 6 := .batch 4252 6 (by decide +kernel)
theorem mass14_2_246 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4258 6 := .batch 4258 6 (by decide +kernel)
theorem mass14_2_252 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4264 6 := .batch 4264 6 (by decide +kernel)
theorem mass14_2_258 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4270 6 := .batch 4270 6 (by decide +kernel)
theorem mass14_2_264 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4276 6 := .batch 4276 6 (by decide +kernel)
theorem mass14_2 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4192 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass14_2_180 (MassTree.append mass14_2_186 mass14_2_192)) (MassTree.append (MassTree.append mass14_2_198 mass14_2_204) (MassTree.append mass14_2_210 mass14_2_216))) (MassTree.append (MassTree.append (MassTree.append mass14_2_222 mass14_2_228) (MassTree.append mass14_2_234 mass14_2_240)) (MassTree.append (MassTree.append mass14_2_246 mass14_2_252) (MassTree.append mass14_2_258 mass14_2_264))))
end Inaba13.Fast
