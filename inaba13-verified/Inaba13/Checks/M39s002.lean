import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_2_144 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28082 4 := .batch 28082 4 (by decide +kernel)
theorem mass39_2_148 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28102 4 := .batch 28102 4 (by decide +kernel)
theorem mass39_2_152 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28122 4 := .batch 28122 4 (by decide +kernel)
theorem mass39_2_156 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28142 4 := .batch 28142 4 (by decide +kernel)
theorem mass39_2_160 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28162 4 := .batch 28162 4 (by decide +kernel)
theorem mass39_2_164 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28182 4 := .batch 28182 4 (by decide +kernel)
theorem mass39_2_168 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28202 4 := .batch 28202 4 (by decide +kernel)
theorem mass39_2_172 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28222 4 := .batch 28222 4 (by decide +kernel)
theorem mass39_2_176 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28242 4 := .batch 28242 4 (by decide +kernel)
theorem mass39_2_180 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28262 4 := .batch 28262 4 (by decide +kernel)
theorem mass39_2_184 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28282 4 := .batch 28282 4 (by decide +kernel)
theorem mass39_2_188 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28302 4 := .batch 28302 4 (by decide +kernel)
theorem mass39_2_192 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28322 4 := .batch 28322 4 (by decide +kernel)
theorem mass39_2_196 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28342 4 := .batch 28342 4 (by decide +kernel)
theorem mass39_2_200 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28362 4 := .batch 28362 4 (by decide +kernel)
theorem mass39_2_204 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28382 4 := .batch 28382 4 (by decide +kernel)
theorem mass39_2_208 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28402 4 := .batch 28402 4 (by decide +kernel)
theorem mass39_2_212 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28422 4 := .batch 28422 4 (by decide +kernel)
theorem mass39_2 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28082 72 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass39_2_144 mass39_2_148) (MassTree.append mass39_2_152 mass39_2_156)) (MassTree.append (MassTree.append mass39_2_160 mass39_2_164) (MassTree.append mass39_2_168 (MassTree.append mass39_2_172 mass39_2_176)))) (MassTree.append (MassTree.append (MassTree.append mass39_2_180 mass39_2_184) (MassTree.append mass39_2_188 mass39_2_192)) (MassTree.append (MassTree.append mass39_2_196 mass39_2_200) (MassTree.append mass39_2_204 (MassTree.append mass39_2_208 mass39_2_212)))))
end Inaba13.Fast
