import Inaba13.Checks.M29s000
import Inaba13.Checks.M29s001
import Inaba13.Checks.M29s002
import Inaba13.Checks.M29s003
import Inaba13.Checks.M29s004
import Inaba13.Checks.M29s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums29 : MassTree weights3 832 3 rx1150 ry1150 2300 23399510000 9153 416 :=
  (MassTree.append (MassTree.append mass29_0 (MassTree.append mass29_1 mass29_2)) (MassTree.append mass29_3 (MassTree.append mass29_4 mass29_5)))
end Inaba13.Fast
