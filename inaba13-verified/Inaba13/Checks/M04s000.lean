import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R270
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass4_0_0 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 972 23 := .batch 972 23 (by decide +kernel)
theorem mass4_0_23 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 995 23 := .batch 995 23 (by decide +kernel)
theorem mass4_0_46 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1018 23 := .batch 1018 23 (by decide +kernel)
theorem mass4_0_69 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1041 23 := .batch 1041 23 (by decide +kernel)
theorem mass4_0_92 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1064 23 := .batch 1064 23 (by decide +kernel)
theorem mass4_0_115 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1087 23 := .batch 1087 23 (by decide +kernel)
theorem mass4_0_138 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1110 23 := .batch 1110 23 (by decide +kernel)
theorem mass4_0_161 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1133 23 := .batch 1133 23 (by decide +kernel)
theorem mass4_0_184 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1156 23 := .batch 1156 23 (by decide +kernel)
theorem mass4_0_207 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1179 23 := .batch 1179 23 (by decide +kernel)
theorem mass4_0_230 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 1202 14 := .batch 1202 14 (by decide +kernel)
theorem mass4_0 : MassTree weights0 1216 1 rx270 ry270 540 5472630000 972 244 :=
  (MassTree.append (MassTree.append (MassTree.append mass4_0_0 mass4_0_23) (MassTree.append mass4_0_46 (MassTree.append mass4_0_69 mass4_0_92))) (MassTree.append (MassTree.append mass4_0_115 (MassTree.append mass4_0_138 mass4_0_161)) (MassTree.append mass4_0_184 (MassTree.append mass4_0_207 mass4_0_230))))
end Inaba13.Fast
