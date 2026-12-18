import Inaba13.MassTree
import Inaba13.Checks.W00
import Inaba13.Checks.R530
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass9_1_176 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2364 11 := .batch 2364 11 (by decide +kernel)
theorem mass9_1_187 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2375 11 := .batch 2375 11 (by decide +kernel)
theorem mass9_1_198 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2386 8 := .batch 2386 8 (by decide +kernel)
theorem mass9_1 : MassTree weights0 1216 1 rx530 ry530 1060 10742570000 2364 30 :=
  (MassTree.append mass9_1_176 (MassTree.append mass9_1_187 mass9_1_198))
end Inaba13.Fast
