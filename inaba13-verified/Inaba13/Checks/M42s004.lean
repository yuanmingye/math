import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_4_240 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34034 4 := .batch 34034 4 (by decide +kernel)
theorem mass42_4_244 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34054 4 := .batch 34054 4 (by decide +kernel)
theorem mass42_4_248 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34074 4 := .batch 34074 4 (by decide +kernel)
theorem mass42_4_252 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34094 4 := .batch 34094 4 (by decide +kernel)
theorem mass42_4_256 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34114 4 := .batch 34114 4 (by decide +kernel)
theorem mass42_4_260 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34134 4 := .batch 34134 4 (by decide +kernel)
theorem mass42_4_264 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34154 4 := .batch 34154 4 (by decide +kernel)
theorem mass42_4_268 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34174 4 := .batch 34174 4 (by decide +kernel)
theorem mass42_4_272 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34194 4 := .batch 34194 4 (by decide +kernel)
theorem mass42_4_276 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34214 4 := .batch 34214 4 (by decide +kernel)
theorem mass42_4_280 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34234 4 := .batch 34234 4 (by decide +kernel)
theorem mass42_4_284 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34254 4 := .batch 34254 4 (by decide +kernel)
theorem mass42_4_288 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34274 4 := .batch 34274 4 (by decide +kernel)
theorem mass42_4_292 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34294 4 := .batch 34294 4 (by decide +kernel)
theorem mass42_4_296 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34314 4 := .batch 34314 4 (by decide +kernel)
theorem mass42_4 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 34034 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_4_240 (MassTree.append mass42_4_244 mass42_4_248)) (MassTree.append (MassTree.append mass42_4_252 mass42_4_256) (MassTree.append mass42_4_260 mass42_4_264))) (MassTree.append (MassTree.append (MassTree.append mass42_4_268 mass42_4_272) (MassTree.append mass42_4_276 mass42_4_280)) (MassTree.append (MassTree.append mass42_4_284 mass42_4_288) (MassTree.append mass42_4_292 mass42_4_296))))
end Inaba13.Fast
