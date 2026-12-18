import Inaba13.Checks.M42s000
import Inaba13.Checks.M42s001
import Inaba13.Checks.M42s002
import Inaba13.Checks.M42s003
import Inaba13.Checks.M42s004
import Inaba13.Checks.M42s005
import Inaba13.Checks.M42s006
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums42 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32834 365 :=
  (MassTree.append (MassTree.append mass42_0 (MassTree.append mass42_1 mass42_2)) (MassTree.append (MassTree.append mass42_3 mass42_4) (MassTree.append mass42_5 mass42_6)))
end Inaba13.Fast
