import Inaba13.Checks.M15s000
import Inaba13.Checks.M15s001
import Inaba13.Checks.M15s002
import Inaba13.Checks.M15s003
import Inaba13.Checks.M15s004
import Inaba13.Checks.M15s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums15 : MassTree weights0 1216 1 rx1093 ry1093 2186 22154017000 4499 441 :=
  (MassTree.append (MassTree.append mass15_0 (MassTree.append mass15_1 mass15_2)) (MassTree.append mass15_3 (MassTree.append mass15_4 mass15_5)))
end Inaba13.Fast
