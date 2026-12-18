import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R996
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass14_1_90 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4102 6 := .batch 4102 6 (by decide +kernel)
theorem mass14_1_96 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4108 6 := .batch 4108 6 (by decide +kernel)
theorem mass14_1_102 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4114 6 := .batch 4114 6 (by decide +kernel)
theorem mass14_1_108 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4120 6 := .batch 4120 6 (by decide +kernel)
theorem mass14_1_114 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4126 6 := .batch 4126 6 (by decide +kernel)
theorem mass14_1_120 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4132 6 := .batch 4132 6 (by decide +kernel)
theorem mass14_1_126 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4138 6 := .batch 4138 6 (by decide +kernel)
theorem mass14_1_132 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4144 6 := .batch 4144 6 (by decide +kernel)
theorem mass14_1_138 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4150 6 := .batch 4150 6 (by decide +kernel)
theorem mass14_1_144 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4156 6 := .batch 4156 6 (by decide +kernel)
theorem mass14_1_150 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4162 6 := .batch 4162 6 (by decide +kernel)
theorem mass14_1_156 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4168 6 := .batch 4168 6 (by decide +kernel)
theorem mass14_1_162 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4174 6 := .batch 4174 6 (by decide +kernel)
theorem mass14_1_168 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4180 6 := .batch 4180 6 (by decide +kernel)
theorem mass14_1_174 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4186 6 := .batch 4186 6 (by decide +kernel)
theorem mass14_1 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4102 90 :=
  (MassTree.append (MassTree.append (MassTree.append mass14_1_90 (MassTree.append mass14_1_96 mass14_1_102)) (MassTree.append (MassTree.append mass14_1_108 mass14_1_114) (MassTree.append mass14_1_120 mass14_1_126))) (MassTree.append (MassTree.append (MassTree.append mass14_1_132 mass14_1_138) (MassTree.append mass14_1_144 mass14_1_150)) (MassTree.append (MassTree.append mass14_1_156 mass14_1_162) (MassTree.append mass14_1_168 mass14_1_174))))
end Inaba13.Fast
