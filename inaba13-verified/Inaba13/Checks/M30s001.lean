import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R569
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass30_1_160 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12202 10 := .batch 12202 10 (by decide +kernel)
theorem mass30_1_170 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12252 10 := .batch 12252 10 (by decide +kernel)
theorem mass30_1_180 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12302 10 := .batch 12302 10 (by decide +kernel)
theorem mass30_1_190 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12352 10 := .batch 12352 10 (by decide +kernel)
theorem mass30_1_200 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12402 10 := .batch 12402 10 (by decide +kernel)
theorem mass30_1_210 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12452 10 := .batch 12452 10 (by decide +kernel)
theorem mass30_1_220 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12502 10 := .batch 12502 10 (by decide +kernel)
theorem mass30_1_230 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12552 10 := .batch 12552 10 (by decide +kernel)
theorem mass30_1_240 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12602 10 := .batch 12602 10 (by decide +kernel)
theorem mass30_1_250 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12652 10 := .batch 12652 10 (by decide +kernel)
theorem mass30_1_260 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12702 10 := .batch 12702 10 (by decide +kernel)
theorem mass30_1_270 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12752 4 := .batch 12752 4 (by decide +kernel)
theorem mass30_1 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 12202 114 :=
  (MassTree.append (MassTree.append (MassTree.append mass30_1_160 (MassTree.append mass30_1_170 mass30_1_180)) (MassTree.append mass30_1_190 (MassTree.append mass30_1_200 mass30_1_210))) (MassTree.append (MassTree.append mass30_1_220 (MassTree.append mass30_1_230 mass30_1_240)) (MassTree.append mass30_1_250 (MassTree.append mass30_1_260 mass30_1_270))))
end Inaba13.Fast
