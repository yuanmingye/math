import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R1012
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass28_3_270 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9131 6 := .batch 9131 6 (by decide +kernel)
theorem mass28_3_276 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9149 2 := .batch 9149 2 (by decide +kernel)
theorem mass28_3 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 9131 8 :=
  (MassTree.append mass28_3_270 mass28_3_276)
end Inaba13.Fast
