import Inaba13.Checks.M14s000
import Inaba13.Checks.M14s001
import Inaba13.Checks.M14s002
import Inaba13.Checks.M14s003
import Inaba13.Checks.M14s004
import Inaba13.Checks.M14s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums14 : MassTree weights0 1216 1 rx996 ry996 1992 20187924000 4012 488 :=
  (MassTree.append (MassTree.append mass14_0 (MassTree.append mass14_1 mass14_2)) (MassTree.append mass14_3 (MassTree.append mass14_4 mass14_5)))
end Inaba13.Fast
