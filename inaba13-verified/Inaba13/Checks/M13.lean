import Inaba13.Checks.M13s000
import Inaba13.Checks.M13s001
import Inaba13.Checks.M13s002
import Inaba13.Checks.M13s003
import Inaba13.Checks.M13s004
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums13 : MassTree weights0 1216 1 rx888 ry888 1776 17998872000 3526 487 :=
  (MassTree.append (MassTree.append mass13_0 mass13_1) (MassTree.append mass13_2 (MassTree.append mass13_3 mass13_4)))
end Inaba13.Fast
