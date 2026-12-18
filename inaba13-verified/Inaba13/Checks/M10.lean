import Inaba13.Checks.M10s000
import Inaba13.Checks.M10s001
import Inaba13.Checks.M10s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums10 : MassTree weights0 1216 1 rx619 ry619 1238 12546511000 2470 327 :=
  (MassTree.append mass10_0 (MassTree.append mass10_1 mass10_2))
end Inaba13.Fast
