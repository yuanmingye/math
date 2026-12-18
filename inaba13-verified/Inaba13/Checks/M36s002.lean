import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1057
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass36_2_170 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22740 5 := .batch 22740 5 (by decide +kernel)
theorem mass36_2_175 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22765 5 := .batch 22765 5 (by decide +kernel)
theorem mass36_2_180 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22790 5 := .batch 22790 5 (by decide +kernel)
theorem mass36_2_185 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22815 5 := .batch 22815 5 (by decide +kernel)
theorem mass36_2_190 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22840 5 := .batch 22840 5 (by decide +kernel)
theorem mass36_2_195 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22865 5 := .batch 22865 5 (by decide +kernel)
theorem mass36_2_200 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22890 5 := .batch 22890 5 (by decide +kernel)
theorem mass36_2_205 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22915 5 := .batch 22915 5 (by decide +kernel)
theorem mass36_2_210 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22940 5 := .batch 22940 5 (by decide +kernel)
theorem mass36_2_215 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22965 5 := .batch 22965 5 (by decide +kernel)
theorem mass36_2_220 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22990 5 := .batch 22990 5 (by decide +kernel)
theorem mass36_2_225 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23015 5 := .batch 23015 5 (by decide +kernel)
theorem mass36_2_230 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23040 5 := .batch 23040 5 (by decide +kernel)
theorem mass36_2_235 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23065 5 := .batch 23065 5 (by decide +kernel)
theorem mass36_2_240 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23090 5 := .batch 23090 5 (by decide +kernel)
theorem mass36_2_245 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23115 5 := .batch 23115 5 (by decide +kernel)
theorem mass36_2_250 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 23140 5 := .batch 23140 5 (by decide +kernel)
theorem mass36_2 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 22740 85 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass36_2_170 mass36_2_175) (MassTree.append mass36_2_180 mass36_2_185)) (MassTree.append (MassTree.append mass36_2_190 mass36_2_195) (MassTree.append mass36_2_200 mass36_2_205))) (MassTree.append (MassTree.append (MassTree.append mass36_2_210 mass36_2_215) (MassTree.append mass36_2_220 mass36_2_225)) (MassTree.append (MassTree.append mass36_2_230 mass36_2_235) (MassTree.append mass36_2_240 (MassTree.append mass36_2_245 mass36_2_250)))))
end Inaba13.Fast
