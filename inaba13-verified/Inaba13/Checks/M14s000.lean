import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_0_0 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4012 6 := .batch 4012 6 (by decide +kernel)
theorem mass14_0_6 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4018 6 := .batch 4018 6 (by decide +kernel)
theorem mass14_0_12 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4024 6 := .batch 4024 6 (by decide +kernel)
theorem mass14_0_18 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4030 6 := .batch 4030 6 (by decide +kernel)
theorem mass14_0_24 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4036 6 := .batch 4036 6 (by decide +kernel)
theorem mass14_0_30 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4042 6 := .batch 4042 6 (by decide +kernel)
theorem mass14_0_36 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4048 6 := .batch 4048 6 (by decide +kernel)
theorem mass14_0_42 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4054 6 := .batch 4054 6 (by decide +kernel)
theorem mass14_0_48 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4060 6 := .batch 4060 6 (by decide +kernel)
theorem mass14_0_54 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4066 6 := .batch 4066 6 (by decide +kernel)
theorem mass14_0_60 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4072 6 := .batch 4072 6 (by decide +kernel)
theorem mass14_0_66 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4078 6 := .batch 4078 6 (by decide +kernel)
theorem mass14_0_72 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4084 6 := .batch 4084 6 (by decide +kernel)
theorem mass14_0_78 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4090 6 := .batch 4090 6 (by decide +kernel)
theorem mass14_0_84 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4096 6 := .batch 4096 6 (by decide +kernel)
theorem mass14_0 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4012 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass14_0_0 (MassTree.append mass14_0_6 mass14_0_12)) (MassTree.append (MassTree.append mass14_0_18 mass14_0_24) (MassTree.append mass14_0_30 mass14_0_36))) (MassTree.append (MassTree.append (MassTree.append mass14_0_42 mass14_0_48) (MassTree.append mass14_0_54 mass14_0_60)) (MassTree.append (MassTree.append mass14_0_66 mass14_0_72) (MassTree.append mass14_0_78 mass14_0_84))))
end Inaba13.Fast
