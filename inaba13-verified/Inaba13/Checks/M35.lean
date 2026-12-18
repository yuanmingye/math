import Inaba13.Checks.M35s000
import Inaba13.Checks.M35s001
import Inaba13.Checks.M35s002
import Inaba13.Checks.M35s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums35 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20066 365 :=
  (MassTree.append (MassTree.append mass35_0 mass35_1) (MassTree.append mass35_2 mass35_3))
end Inaba13.Fast
