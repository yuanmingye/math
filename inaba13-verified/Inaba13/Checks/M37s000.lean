import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1138
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass37_0_0 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23714 5 := .batch 23714 5 (by decide +kernel)
theorem mass37_0_5 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23739 5 := .batch 23739 5 (by decide +kernel)
theorem mass37_0_10 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23764 5 := .batch 23764 5 (by decide +kernel)
theorem mass37_0_15 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23789 5 := .batch 23789 5 (by decide +kernel)
theorem mass37_0_20 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23814 5 := .batch 23814 5 (by decide +kernel)
theorem mass37_0_25 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23839 5 := .batch 23839 5 (by decide +kernel)
theorem mass37_0_30 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23864 5 := .batch 23864 5 (by decide +kernel)
theorem mass37_0_35 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23889 5 := .batch 23889 5 (by decide +kernel)
theorem mass37_0_40 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23914 5 := .batch 23914 5 (by decide +kernel)
theorem mass37_0_45 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23939 5 := .batch 23939 5 (by decide +kernel)
theorem mass37_0_50 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23964 5 := .batch 23964 5 (by decide +kernel)
theorem mass37_0_55 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23989 5 := .batch 23989 5 (by decide +kernel)
theorem mass37_0_60 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24014 5 := .batch 24014 5 (by decide +kernel)
theorem mass37_0_65 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24039 5 := .batch 24039 5 (by decide +kernel)
theorem mass37_0_70 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24064 5 := .batch 24064 5 (by decide +kernel)
theorem mass37_0_75 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 24089 5 := .batch 24089 5 (by decide +kernel)
theorem mass37_0 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23714 80 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass37_0_0 mass37_0_5) (MassTree.append mass37_0_10 mass37_0_15)) (MassTree.append (MassTree.append mass37_0_20 mass37_0_25) (MassTree.append mass37_0_30 mass37_0_35))) (MassTree.append (MassTree.append (MassTree.append mass37_0_40 mass37_0_45) (MassTree.append mass37_0_50 mass37_0_55)) (MassTree.append (MassTree.append mass37_0_60 mass37_0_65) (MassTree.append mass37_0_70 mass37_0_75))))
end Inaba13.Fast
