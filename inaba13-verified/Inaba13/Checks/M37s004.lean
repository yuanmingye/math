import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1138
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass37_4_320 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25314 5 := .batch 25314 5 (by decide +kernel)
theorem mass37_4_325 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25339 5 := .batch 25339 5 (by decide +kernel)
theorem mass37_4_330 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25364 5 := .batch 25364 5 (by decide +kernel)
theorem mass37_4_335 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25389 5 := .batch 25389 5 (by decide +kernel)
theorem mass37_4_340 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25414 5 := .batch 25414 5 (by decide +kernel)
theorem mass37_4_345 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25439 5 := .batch 25439 5 (by decide +kernel)
theorem mass37_4_350 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25464 5 := .batch 25464 5 (by decide +kernel)
theorem mass37_4_355 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25489 5 := .batch 25489 5 (by decide +kernel)
theorem mass37_4_360 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25514 5 := .batch 25514 5 (by decide +kernel)
theorem mass37_4 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25314 45 :=
  (MassTree.append (MassTree.append (MassTree.append mass37_4_320 mass37_4_325) (MassTree.append mass37_4_330 mass37_4_335)) (MassTree.append (MassTree.append mass37_4_340 mass37_4_345) (MassTree.append mass37_4_350 (MassTree.append mass37_4_355 mass37_4_360))))
end Inaba13.Fast
