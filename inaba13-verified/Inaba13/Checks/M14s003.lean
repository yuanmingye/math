import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_3_270 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4282 6 := .batch 4282 6 (by decide +kernel)
theorem mass14_3_276 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4288 6 := .batch 4288 6 (by decide +kernel)
theorem mass14_3_282 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4294 6 := .batch 4294 6 (by decide +kernel)
theorem mass14_3_288 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4300 6 := .batch 4300 6 (by decide +kernel)
theorem mass14_3_294 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4306 6 := .batch 4306 6 (by decide +kernel)
theorem mass14_3_300 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4312 6 := .batch 4312 6 (by decide +kernel)
theorem mass14_3_306 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4318 6 := .batch 4318 6 (by decide +kernel)
theorem mass14_3_312 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4324 6 := .batch 4324 6 (by decide +kernel)
theorem mass14_3_318 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4330 6 := .batch 4330 6 (by decide +kernel)
theorem mass14_3_324 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4336 6 := .batch 4336 6 (by decide +kernel)
theorem mass14_3_330 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4342 6 := .batch 4342 6 (by decide +kernel)
theorem mass14_3_336 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4348 6 := .batch 4348 6 (by decide +kernel)
theorem mass14_3_342 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4354 6 := .batch 4354 6 (by decide +kernel)
theorem mass14_3_348 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4360 6 := .batch 4360 6 (by decide +kernel)
theorem mass14_3_354 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4366 6 := .batch 4366 6 (by decide +kernel)
theorem mass14_3 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4282 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass14_3_270 (MassTree.append mass14_3_276 mass14_3_282)) (MassTree.append (MassTree.append mass14_3_288 mass14_3_294) (MassTree.append mass14_3_300 mass14_3_306))) (MassTree.append (MassTree.append (MassTree.append mass14_3_312 mass14_3_318) (MassTree.append mass14_3_324 mass14_3_330)) (MassTree.append (MassTree.append mass14_3_336 mass14_3_342) (MassTree.append mass14_3_348 mass14_3_354))))
end Inaba13.Fast
