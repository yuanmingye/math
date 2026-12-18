import Inaba13.Checks.M41s000
import Inaba13.Checks.M41s001
import Inaba13.Checks.M41s002
import Inaba13.Checks.M41s003
import Inaba13.Checks.M41s004
import Inaba13.Checks.M41s005
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums41 : MassTree weights4 912 5 rx1463 ry1463 2926 29768246200 31010 365 :=
  (MassTree.append (MassTree.append mass41_0 (MassTree.append mass41_1 mass41_2)) (MassTree.append mass41_3 (MassTree.append mass41_4 mass41_5)))
end Inaba13.Fast
