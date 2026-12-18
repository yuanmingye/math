import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R976
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass35_0_0 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20066 6 := .batch 20066 6 (by decide +kernel)
theorem mass35_0_6 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20096 6 := .batch 20096 6 (by decide +kernel)
theorem mass35_0_12 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20126 6 := .batch 20126 6 (by decide +kernel)
theorem mass35_0_18 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20156 6 := .batch 20156 6 (by decide +kernel)
theorem mass35_0_24 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20186 6 := .batch 20186 6 (by decide +kernel)
theorem mass35_0_30 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20216 6 := .batch 20216 6 (by decide +kernel)
theorem mass35_0_36 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20246 6 := .batch 20246 6 (by decide +kernel)
theorem mass35_0_42 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20276 6 := .batch 20276 6 (by decide +kernel)
theorem mass35_0_48 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20306 6 := .batch 20306 6 (by decide +kernel)
theorem mass35_0_54 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20336 6 := .batch 20336 6 (by decide +kernel)
theorem mass35_0_60 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20366 6 := .batch 20366 6 (by decide +kernel)
theorem mass35_0_66 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20396 6 := .batch 20396 6 (by decide +kernel)
theorem mass35_0_72 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20426 6 := .batch 20426 6 (by decide +kernel)
theorem mass35_0_78 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20456 6 := .batch 20456 6 (by decide +kernel)
theorem mass35_0_84 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20486 6 := .batch 20486 6 (by decide +kernel)
theorem mass35_0_90 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20516 6 := .batch 20516 6 (by decide +kernel)
theorem mass35_0 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20066 96 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass35_0_0 mass35_0_6) (MassTree.append mass35_0_12 mass35_0_18)) (MassTree.append (MassTree.append mass35_0_24 mass35_0_30) (MassTree.append mass35_0_36 mass35_0_42))) (MassTree.append (MassTree.append (MassTree.append mass35_0_48 mass35_0_54) (MassTree.append mass35_0_60 mass35_0_66)) (MassTree.append (MassTree.append mass35_0_72 mass35_0_78) (MassTree.append mass35_0_84 mass35_0_90))))
end Inaba13.Fast
