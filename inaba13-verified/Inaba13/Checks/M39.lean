import Inaba13.Checks.M39s000
import Inaba13.Checks.M39s001
import Inaba13.Checks.M39s002
import Inaba13.Checks.M39s003
import Inaba13.Checks.M39s004
import Inaba13.Checks.M39s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums39 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27362 365 :=
  (MassTree.append (MassTree.append mass39_0 (MassTree.append mass39_1 mass39_2)) (MassTree.append mass39_3 (MassTree.append mass39_4 mass39_5)))
end Inaba13.Fast
