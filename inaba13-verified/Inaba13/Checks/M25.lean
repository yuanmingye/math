import Inaba13.Checks.M25s000
import Inaba13.Checks.M25s001
import Inaba13.Checks.M25s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums25 : MassTree weights3 832 3 rx736 ry736 1472 14975686400 5825 278 :=
  (MassTree.append mass25_0 (MassTree.append mass25_1 mass25_2))
end Inaba13.Fast
