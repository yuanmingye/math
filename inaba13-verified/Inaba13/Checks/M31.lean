import Inaba13.Checks.M31s000
import Inaba13.Checks.M31s001
import Inaba13.Checks.M31s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums31 : MassTree weights4 912 5 rx651 ry651 1302 13246157400 12770 365 :=
  (MassTree.append mass31_0 (MassTree.append mass31_1 mass31_2))
end Inaba13.Fast
