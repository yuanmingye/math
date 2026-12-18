import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1707
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass44_2_108 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37022 3 := .batch 37022 3 (by decide +kernel)
theorem mass44_2_111 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37037 3 := .batch 37037 3 (by decide +kernel)
theorem mass44_2_114 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37052 3 := .batch 37052 3 (by decide +kernel)
theorem mass44_2_117 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37067 3 := .batch 37067 3 (by decide +kernel)
theorem mass44_2_120 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37082 3 := .batch 37082 3 (by decide +kernel)
theorem mass44_2_123 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37097 3 := .batch 37097 3 (by decide +kernel)
theorem mass44_2_126 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37112 3 := .batch 37112 3 (by decide +kernel)
theorem mass44_2_129 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37127 3 := .batch 37127 3 (by decide +kernel)
theorem mass44_2_132 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37142 3 := .batch 37142 3 (by decide +kernel)
theorem mass44_2_135 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37157 3 := .batch 37157 3 (by decide +kernel)
theorem mass44_2_138 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37172 3 := .batch 37172 3 (by decide +kernel)
theorem mass44_2_141 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37187 3 := .batch 37187 3 (by decide +kernel)
theorem mass44_2_144 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37202 3 := .batch 37202 3 (by decide +kernel)
theorem mass44_2_147 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37217 3 := .batch 37217 3 (by decide +kernel)
theorem mass44_2_150 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37232 3 := .batch 37232 3 (by decide +kernel)
theorem mass44_2_153 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37247 3 := .batch 37247 3 (by decide +kernel)
theorem mass44_2_156 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37262 3 := .batch 37262 3 (by decide +kernel)
theorem mass44_2_159 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37277 3 := .batch 37277 3 (by decide +kernel)
theorem mass44_2 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 37022 54 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass44_2_108 mass44_2_111) (MassTree.append mass44_2_114 mass44_2_117)) (MassTree.append (MassTree.append mass44_2_120 mass44_2_123) (MassTree.append mass44_2_126 (MassTree.append mass44_2_129 mass44_2_132)))) (MassTree.append (MassTree.append (MassTree.append mass44_2_135 mass44_2_138) (MassTree.append mass44_2_141 mass44_2_144)) (MassTree.append (MassTree.append mass44_2_147 mass44_2_150) (MassTree.append mass44_2_153 (MassTree.append mass44_2_156 mass44_2_159)))))
end Inaba13.Fast
