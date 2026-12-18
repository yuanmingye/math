import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R569
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass30_0_0 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11402 10 := .batch 11402 10 (by decide +kernel)
theorem mass30_0_10 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11452 10 := .batch 11452 10 (by decide +kernel)
theorem mass30_0_20 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11502 10 := .batch 11502 10 (by decide +kernel)
theorem mass30_0_30 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11552 10 := .batch 11552 10 (by decide +kernel)
theorem mass30_0_40 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11602 10 := .batch 11602 10 (by decide +kernel)
theorem mass30_0_50 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11652 10 := .batch 11652 10 (by decide +kernel)
theorem mass30_0_60 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11702 10 := .batch 11702 10 (by decide +kernel)
theorem mass30_0_70 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11752 10 := .batch 11752 10 (by decide +kernel)
theorem mass30_0_80 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11802 10 := .batch 11802 10 (by decide +kernel)
theorem mass30_0_90 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11852 10 := .batch 11852 10 (by decide +kernel)
theorem mass30_0_100 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11902 10 := .batch 11902 10 (by decide +kernel)
theorem mass30_0_110 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11952 10 := .batch 11952 10 (by decide +kernel)
theorem mass30_0_120 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12002 10 := .batch 12002 10 (by decide +kernel)
theorem mass30_0_130 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12052 10 := .batch 12052 10 (by decide +kernel)
theorem mass30_0_140 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12102 10 := .batch 12102 10 (by decide +kernel)
theorem mass30_0_150 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12152 10 := .batch 12152 10 (by decide +kernel)
theorem mass30_0 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11402 160 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass30_0_0 mass30_0_10) (MassTree.append mass30_0_20 mass30_0_30)) (MassTree.append (MassTree.append mass30_0_40 mass30_0_50) (MassTree.append mass30_0_60 mass30_0_70))) (MassTree.append (MassTree.append (MassTree.append mass30_0_80 mass30_0_90) (MassTree.append mass30_0_100 mass30_0_110)) (MassTree.append (MassTree.append mass30_0_120 mass30_0_130) (MassTree.append mass30_0_140 mass30_0_150))))
end Inaba13.Fast
