import Inaba13.Checks.M40s000
import Inaba13.Checks.M40s001
import Inaba13.Checks.M40s002
import Inaba13.Checks.M40s003
import Inaba13.Checks.M40s004
import Inaba13.Checks.M40s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums40 : MassTree weights4 912 5 rx1382 ry1382 2764 28120106800 29186 365 :=
  (MassTree.append (MassTree.append mass40_0 (MassTree.append mass40_1 mass40_2)) (MassTree.append mass40_3 (MassTree.append mass40_4 mass40_5)))
end Inaba13.Fast
