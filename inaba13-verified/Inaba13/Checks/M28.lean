import Inaba13.Checks.M28s000
import Inaba13.Checks.M28s001
import Inaba13.Checks.M28s002
import Inaba13.Checks.M28s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums28 : MassTree weights3 832 3 rx1012 ry1012 2024 20591568800 8321 278 :=
  (MassTree.append (MassTree.append mass28_0 mass28_1) (MassTree.append mass28_2 mass28_3))
end Inaba13.Fast
