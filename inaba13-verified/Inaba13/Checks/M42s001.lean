import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_1_60 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33134 4 := .batch 33134 4 (by decide +kernel)
theorem mass42_1_64 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33154 4 := .batch 33154 4 (by decide +kernel)
theorem mass42_1_68 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33174 4 := .batch 33174 4 (by decide +kernel)
theorem mass42_1_72 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33194 4 := .batch 33194 4 (by decide +kernel)
theorem mass42_1_76 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33214 4 := .batch 33214 4 (by decide +kernel)
theorem mass42_1_80 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33234 4 := .batch 33234 4 (by decide +kernel)
theorem mass42_1_84 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33254 4 := .batch 33254 4 (by decide +kernel)
theorem mass42_1_88 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33274 4 := .batch 33274 4 (by decide +kernel)
theorem mass42_1_92 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33294 4 := .batch 33294 4 (by decide +kernel)
theorem mass42_1_96 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33314 4 := .batch 33314 4 (by decide +kernel)
theorem mass42_1_100 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33334 4 := .batch 33334 4 (by decide +kernel)
theorem mass42_1_104 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33354 4 := .batch 33354 4 (by decide +kernel)
theorem mass42_1_108 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33374 4 := .batch 33374 4 (by decide +kernel)
theorem mass42_1_112 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33394 4 := .batch 33394 4 (by decide +kernel)
theorem mass42_1_116 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33414 4 := .batch 33414 4 (by decide +kernel)
theorem mass42_1 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33134 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_1_60 (MassTree.append mass42_1_64 mass42_1_68)) (MassTree.append (MassTree.append mass42_1_72 mass42_1_76) (MassTree.append mass42_1_80 mass42_1_84))) (MassTree.append (MassTree.append (MassTree.append mass42_1_88 mass42_1_92) (MassTree.append mass42_1_96 mass42_1_100)) (MassTree.append (MassTree.append mass42_1_104 mass42_1_108) (MassTree.append mass42_1_112 mass42_1_116))))
end Inaba13.Fast
