import Inaba13.Checks.M37s000
import Inaba13.Checks.M37s001
import Inaba13.Checks.M37s002
import Inaba13.Checks.M37s003
import Inaba13.Checks.M37s004
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums37 : MassTree weights4 912 5 rx1138 ry1138 2276 23155341200 23714 365 :=
  (MassTree.append (MassTree.append mass37_0 mass37_1) (MassTree.append mass37_2 (MassTree.append mass37_3 mass37_4)))
end Inaba13.Fast
