import Inaba13.Checks.M47s000
import Inaba13.Checks.M47s001
import Inaba13.Checks.M47s002
import Inaba13.Checks.M47s003
import Inaba13.Checks.M47s004
import Inaba13.Checks.M47s005
import Inaba13.Checks.M47s006
import Inaba13.Checks.M47s007
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums47 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 41954 365 :=
  (MassTree.append (MassTree.append (MassTree.append mass47_0 mass47_1) (MassTree.append mass47_2 mass47_3)) (MassTree.append (MassTree.append mass47_4 mass47_5) (MassTree.append mass47_6 mass47_7)))
end Inaba13.Fast
