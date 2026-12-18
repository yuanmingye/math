import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R736
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass25_2_256 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6593 8 := .batch 6593 8 (by decide +kernel)
theorem mass25_2_264 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6617 8 := .batch 6617 8 (by decide +kernel)
theorem mass25_2_272 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6641 6 := .batch 6641 6 (by decide +kernel)
theorem mass25_2 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 6593 22 :=
  (MassTree.append mass25_2_256 (MassTree.append mass25_2_264 mass25_2_272))
end Inaba13.Fast
