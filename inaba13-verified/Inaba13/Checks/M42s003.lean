import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_3_180 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33734 4 := .batch 33734 4 (by decide +kernel)
theorem mass42_3_184 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33754 4 := .batch 33754 4 (by decide +kernel)
theorem mass42_3_188 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33774 4 := .batch 33774 4 (by decide +kernel)
theorem mass42_3_192 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33794 4 := .batch 33794 4 (by decide +kernel)
theorem mass42_3_196 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33814 4 := .batch 33814 4 (by decide +kernel)
theorem mass42_3_200 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33834 4 := .batch 33834 4 (by decide +kernel)
theorem mass42_3_204 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33854 4 := .batch 33854 4 (by decide +kernel)
theorem mass42_3_208 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33874 4 := .batch 33874 4 (by decide +kernel)
theorem mass42_3_212 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33894 4 := .batch 33894 4 (by decide +kernel)
theorem mass42_3_216 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33914 4 := .batch 33914 4 (by decide +kernel)
theorem mass42_3_220 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33934 4 := .batch 33934 4 (by decide +kernel)
theorem mass42_3_224 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33954 4 := .batch 33954 4 (by decide +kernel)
theorem mass42_3_228 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33974 4 := .batch 33974 4 (by decide +kernel)
theorem mass42_3_232 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33994 4 := .batch 33994 4 (by decide +kernel)
theorem mass42_3_236 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34014 4 := .batch 34014 4 (by decide +kernel)
theorem mass42_3 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33734 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_3_180 (MassTree.append mass42_3_184 mass42_3_188)) (MassTree.append (MassTree.append mass42_3_192 mass42_3_196) (MassTree.append mass42_3_200 mass42_3_204))) (MassTree.append (MassTree.append (MassTree.append mass42_3_208 mass42_3_212) (MassTree.append mass42_3_216 mass42_3_220)) (MassTree.append (MassTree.append mass42_3_224 mass42_3_228) (MassTree.append mass42_3_232 mass42_3_236))))
end Inaba13.Fast
