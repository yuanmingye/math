import Inaba13.Checks.M21s000
import Inaba13.Checks.M21s001
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums21 : MassTree weights3 832 3 rx460 ry460 920 9359804000 3381 260 :=
  (MassTree.append mass21_0 mass21_1)
end Inaba13.Fast
