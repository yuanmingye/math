import Inaba13.Checks.M44s000
import Inaba13.Checks.M44s001
import Inaba13.Checks.M44s002
import Inaba13.Checks.M44s003
import Inaba13.Checks.M44s004
import Inaba13.Checks.M44s005
import Inaba13.Checks.M44s006
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums44 : MassTree weights4 912 5 rx1707 ry1707 3414 34733011800 36482 365 :=
  (MassTree.append (MassTree.append mass44_0 (MassTree.append mass44_1 mass44_2)) (MassTree.append (MassTree.append mass44_3 mass44_4) (MassTree.append mass44_5 mass44_6)))
end Inaba13.Fast
