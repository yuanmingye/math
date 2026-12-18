import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1138
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass37_3_240 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24914 5 := .batch 24914 5 (by decide +kernel)
theorem mass37_3_245 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24939 5 := .batch 24939 5 (by decide +kernel)
theorem mass37_3_250 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24964 5 := .batch 24964 5 (by decide +kernel)
theorem mass37_3_255 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24989 5 := .batch 24989 5 (by decide +kernel)
theorem mass37_3_260 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25014 5 := .batch 25014 5 (by decide +kernel)
theorem mass37_3_265 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25039 5 := .batch 25039 5 (by decide +kernel)
theorem mass37_3_270 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25064 5 := .batch 25064 5 (by decide +kernel)
theorem mass37_3_275 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25089 5 := .batch 25089 5 (by decide +kernel)
theorem mass37_3_280 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25114 5 := .batch 25114 5 (by decide +kernel)
theorem mass37_3_285 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25139 5 := .batch 25139 5 (by decide +kernel)
theorem mass37_3_290 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25164 5 := .batch 25164 5 (by decide +kernel)
theorem mass37_3_295 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25189 5 := .batch 25189 5 (by decide +kernel)
theorem mass37_3_300 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25214 5 := .batch 25214 5 (by decide +kernel)
theorem mass37_3_305 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25239 5 := .batch 25239 5 (by decide +kernel)
theorem mass37_3_310 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25264 5 := .batch 25264 5 (by decide +kernel)
theorem mass37_3_315 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 25289 5 := .batch 25289 5 (by decide +kernel)
theorem mass37_3 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24914 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass37_3_240 mass37_3_245) (MassTree.append mass37_3_250 mass37_3_255)) (MassTree.append (MassTree.append mass37_3_260 mass37_3_265) (MassTree.append mass37_3_270 mass37_3_275))) (MassTree.append (MassTree.append (MassTree.append mass37_3_280 mass37_3_285) (MassTree.append mass37_3_290 mass37_3_295)) (MassTree.append (MassTree.append mass37_3_300 mass37_3_305) (MassTree.append mass37_3_310 mass37_3_315))))
end Inaba13.Fast
