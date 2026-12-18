import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R460
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass21_1_195 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3966 13 := .batch 3966 13 (by decide +kernel)
theorem mass21_1_208 : MassTree weights3 832 3 rx460 ry460 920 9359804000 4005 13 := .batch 4005 13 (by decide +kernel)
theorem mass21_1_221 : MassTree weights3 832 3 rx460 ry460 920 9359804000 4044 13 := .batch 4044 13 (by decide +kernel)
theorem mass21_1_234 : MassTree weights3 832 3 rx460 ry460 920 9359804000 4083 13 := .batch 4083 13 (by decide +kernel)
theorem mass21_1_247 : MassTree weights3 832 3 rx460 ry460 920 9359804000 4122 13 := .batch 4122 13 (by decide +kernel)
theorem mass21_1 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3966 65 :=
  (MassTree.append (MassTree.append mass21_1_195 mass21_1_208) (MassTree.append mass21_1_221 (MassTree.append mass21_1_234 mass21_1_247)))
end Inaba13.Fast
