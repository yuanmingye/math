import Inaba13.Checks.M36s000
import Inaba13.Checks.M36s001
import Inaba13.Checks.M36s002
import Inaba13.Checks.M36s003
import Inaba13.Checks.M36s004
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums36 : MassTree weights4 912 5 rx1057 ry1057 2114 21507201800 21890 365 :=
  (MassTree.append (MassTree.append mass36_0 mass36_1) (MassTree.append mass36_2 (MassTree.append mass36_3 mass36_4)))
end Inaba13.Fast
