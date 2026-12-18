import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1057
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass36_0_0 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21890 5 := .batch 21890 5 (by decide +kernel)
theorem mass36_0_5 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21915 5 := .batch 21915 5 (by decide +kernel)
theorem mass36_0_10 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21940 5 := .batch 21940 5 (by decide +kernel)
theorem mass36_0_15 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21965 5 := .batch 21965 5 (by decide +kernel)
theorem mass36_0_20 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21990 5 := .batch 21990 5 (by decide +kernel)
theorem mass36_0_25 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22015 5 := .batch 22015 5 (by decide +kernel)
theorem mass36_0_30 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22040 5 := .batch 22040 5 (by decide +kernel)
theorem mass36_0_35 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22065 5 := .batch 22065 5 (by decide +kernel)
theorem mass36_0_40 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22090 5 := .batch 22090 5 (by decide +kernel)
theorem mass36_0_45 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22115 5 := .batch 22115 5 (by decide +kernel)
theorem mass36_0_50 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22140 5 := .batch 22140 5 (by decide +kernel)
theorem mass36_0_55 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22165 5 := .batch 22165 5 (by decide +kernel)
theorem mass36_0_60 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22190 5 := .batch 22190 5 (by decide +kernel)
theorem mass36_0_65 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22215 5 := .batch 22215 5 (by decide +kernel)
theorem mass36_0_70 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22240 5 := .batch 22240 5 (by decide +kernel)
theorem mass36_0_75 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22265 5 := .batch 22265 5 (by decide +kernel)
theorem mass36_0_80 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22290 5 := .batch 22290 5 (by decide +kernel)
theorem mass36_0 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21890 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass36_0_0 mass36_0_5) (MassTree.append mass36_0_10 mass36_0_15)) (MassTree.append (MassTree.append mass36_0_20 mass36_0_25) (MassTree.append mass36_0_30 mass36_0_35))) (MassTree.append (MassTree.append (MassTree.append mass36_0_40 mass36_0_45) (MassTree.append mass36_0_50 mass36_0_55)) (MassTree.append (MassTree.append mass36_0_60 mass36_0_65) (MassTree.append mass36_0_70 (MassTree.append mass36_0_75 mass36_0_80)))))
end Inaba13.Fast
