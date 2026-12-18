import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1138
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass37_1_80 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24114 5 := .batch 24114 5 (by decide +kernel)
theorem mass37_1_85 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24139 5 := .batch 24139 5 (by decide +kernel)
theorem mass37_1_90 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24164 5 := .batch 24164 5 (by decide +kernel)
theorem mass37_1_95 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24189 5 := .batch 24189 5 (by decide +kernel)
theorem mass37_1_100 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24214 5 := .batch 24214 5 (by decide +kernel)
theorem mass37_1_105 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24239 5 := .batch 24239 5 (by decide +kernel)
theorem mass37_1_110 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24264 5 := .batch 24264 5 (by decide +kernel)
theorem mass37_1_115 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24289 5 := .batch 24289 5 (by decide +kernel)
theorem mass37_1_120 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24314 5 := .batch 24314 5 (by decide +kernel)
theorem mass37_1_125 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24339 5 := .batch 24339 5 (by decide +kernel)
theorem mass37_1_130 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24364 5 := .batch 24364 5 (by decide +kernel)
theorem mass37_1_135 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24389 5 := .batch 24389 5 (by decide +kernel)
theorem mass37_1_140 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24414 5 := .batch 24414 5 (by decide +kernel)
theorem mass37_1_145 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24439 5 := .batch 24439 5 (by decide +kernel)
theorem mass37_1_150 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24464 5 := .batch 24464 5 (by decide +kernel)
theorem mass37_1_155 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24489 5 := .batch 24489 5 (by decide +kernel)
theorem mass37_1 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24114 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass37_1_80 mass37_1_85) (MassTree.append mass37_1_90 mass37_1_95)) (MassTree.append (MassTree.append mass37_1_100 mass37_1_105) (MassTree.append mass37_1_110 mass37_1_115))) (MassTree.append (MassTree.append (MassTree.append mass37_1_120 mass37_1_125) (MassTree.append mass37_1_130 mass37_1_135)) (MassTree.append (MassTree.append mass37_1_140 mass37_1_145) (MassTree.append mass37_1_150 mass37_1_155))))
end Inaba13.Fast
