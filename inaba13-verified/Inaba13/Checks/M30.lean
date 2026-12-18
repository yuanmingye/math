import Inaba13.Checks.M30s000
import Inaba13.Checks.M30s001
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums30 : MassTree weights4 912 5 rx569 ry569 1138 11577670600 11402 274 :=
  (MassTree.append mass30_0 mass30_1)
end Inaba13.Fast
