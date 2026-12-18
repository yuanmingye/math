import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R530
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass9_0_0 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2188 11 := .batch 2188 11 (by decide +kernel)
theorem mass9_0_11 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2199 11 := .batch 2199 11 (by decide +kernel)
theorem mass9_0_22 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2210 11 := .batch 2210 11 (by decide +kernel)
theorem mass9_0_33 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2221 11 := .batch 2221 11 (by decide +kernel)
theorem mass9_0_44 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2232 11 := .batch 2232 11 (by decide +kernel)
theorem mass9_0_55 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2243 11 := .batch 2243 11 (by decide +kernel)
theorem mass9_0_66 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2254 11 := .batch 2254 11 (by decide +kernel)
theorem mass9_0_77 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2265 11 := .batch 2265 11 (by decide +kernel)
theorem mass9_0_88 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2276 11 := .batch 2276 11 (by decide +kernel)
theorem mass9_0_99 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2287 11 := .batch 2287 11 (by decide +kernel)
theorem mass9_0_110 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2298 11 := .batch 2298 11 (by decide +kernel)
theorem mass9_0_121 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2309 11 := .batch 2309 11 (by decide +kernel)
theorem mass9_0_132 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2320 11 := .batch 2320 11 (by decide +kernel)
theorem mass9_0_143 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2331 11 := .batch 2331 11 (by decide +kernel)
theorem mass9_0_154 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2342 11 := .batch 2342 11 (by decide +kernel)
theorem mass9_0_165 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2353 11 := .batch 2353 11 (by decide +kernel)
theorem mass9_0 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2188 176 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass9_0_0 mass9_0_11) (MassTree.append mass9_0_22 mass9_0_33)) (MassTree.append (MassTree.append mass9_0_44 mass9_0_55) (MassTree.append mass9_0_66 mass9_0_77))) (MassTree.append (MassTree.append (MassTree.append mass9_0_88 mass9_0_99) (MassTree.append mass9_0_110 mass9_0_121)) (MassTree.append (MassTree.append mass9_0_132 mass9_0_143) (MassTree.append mass9_0_154 mass9_0_165))))
end Inaba13.Fast
