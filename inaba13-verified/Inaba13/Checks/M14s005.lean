import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_5_450 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4462 6 := .batch 4462 6 (by decide +kernel)
theorem mass14_5_456 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4468 6 := .batch 4468 6 (by decide +kernel)
theorem mass14_5_462 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4474 6 := .batch 4474 6 (by decide +kernel)
theorem mass14_5_468 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4480 6 := .batch 4480 6 (by decide +kernel)
theorem mass14_5_474 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4486 6 := .batch 4486 6 (by decide +kernel)
theorem mass14_5_480 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4492 6 := .batch 4492 6 (by decide +kernel)
theorem mass14_5_486 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4498 2 := .batch 4498 2 (by decide +kernel)
theorem mass14_5 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4462 38 :=
  (MassTree.append (MassTree.append mass14_5_450 (MassTree.append mass14_5_456 mass14_5_462)) (MassTree.append (MassTree.append mass14_5_468 mass14_5_474) (MassTree.append mass14_5_480 mass14_5_486)))
end Inaba13.Fast
