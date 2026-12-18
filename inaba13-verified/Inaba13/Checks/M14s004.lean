import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_4_360 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4372 6 := .batch 4372 6 (by decide +kernel)
theorem mass14_4_366 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4378 6 := .batch 4378 6 (by decide +kernel)
theorem mass14_4_372 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4384 6 := .batch 4384 6 (by decide +kernel)
theorem mass14_4_378 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4390 6 := .batch 4390 6 (by decide +kernel)
theorem mass14_4_384 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4396 6 := .batch 4396 6 (by decide +kernel)
theorem mass14_4_390 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4402 6 := .batch 4402 6 (by decide +kernel)
theorem mass14_4_396 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4408 6 := .batch 4408 6 (by decide +kernel)
theorem mass14_4_402 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4414 6 := .batch 4414 6 (by decide +kernel)
theorem mass14_4_408 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4420 6 := .batch 4420 6 (by decide +kernel)
theorem mass14_4_414 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4426 6 := .batch 4426 6 (by decide +kernel)
theorem mass14_4_420 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4432 6 := .batch 4432 6 (by decide +kernel)
theorem mass14_4_426 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4438 6 := .batch 4438 6 (by decide +kernel)
theorem mass14_4_432 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4444 6 := .batch 4444 6 (by decide +kernel)
theorem mass14_4_438 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4450 6 := .batch 4450 6 (by decide +kernel)
theorem mass14_4_444 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4456 6 := .batch 4456 6 (by decide +kernel)
theorem mass14_4 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4372 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass14_4_360 (MassTree.append mass14_4_366 mass14_4_372)) (MassTree.append (MassTree.append mass14_4_378 mass14_4_384) (MassTree.append mass14_4_390 mass14_4_396))) (MassTree.append (MassTree.append (MassTree.append mass14_4_402 mass14_4_408) (MassTree.append mass14_4_414 mass14_4_420)) (MassTree.append (MassTree.append mass14_4_426 mass14_4_432) (MassTree.append mass14_4_438 mass14_4_444))))
end Inaba13.Fast
