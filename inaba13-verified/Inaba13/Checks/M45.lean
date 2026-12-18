import Inaba13.Checks.M45s000
import Inaba13.Checks.M45s001
import Inaba13.Checks.M45s002
import Inaba13.Checks.M45s003
import Inaba13.Checks.M45s004
import Inaba13.Checks.M45s005
import Inaba13.Checks.M45s006
import Inaba13.Checks.M45s007
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums45 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38306 365 :=
  (MassTree.append (MassTree.append (MassTree.append mass45_0 mass45_1) (MassTree.append mass45_2 mass45_3)) (MassTree.append (MassTree.append mass45_4 mass45_5) (MassTree.append mass45_6 mass45_7)))
end Inaba13.Fast
