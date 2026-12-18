import Inaba13.Checks.M43s000
import Inaba13.Checks.M43s001
import Inaba13.Checks.M43s002
import Inaba13.Checks.M43s003
import Inaba13.Checks.M43s004
import Inaba13.Checks.M43s005
import Inaba13.Checks.M43s006
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums43 : MassTree weights4 912 5 rx1626 ry1626 3252 33084872400 34658 365 :=
  (MassTree.append (MassTree.append mass43_0 (MassTree.append mass43_1 mass43_2)) (MassTree.append (MassTree.append mass43_3 mass43_4) (MassTree.append mass43_5 mass43_6)))
end Inaba13.Fast
