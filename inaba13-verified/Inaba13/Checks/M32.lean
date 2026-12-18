import Inaba13.Checks.M32s000
import Inaba13.Checks.M32s001
import Inaba13.Checks.M32s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums32 : MassTree weights4 912 5 rx732 ry732 1464 14894296800 14594 365 :=
  (MassTree.append mass32_0 (MassTree.append mass32_1 mass32_2))
end Inaba13.Fast
