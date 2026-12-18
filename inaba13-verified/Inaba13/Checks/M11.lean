import Inaba13.Checks.M11s000
import Inaba13.Checks.M11s001
import Inaba13.Checks.M11s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums11 : MassTree weights0 1216 1 rx700 ry700 1400 14188300000 2796 366 :=
  (MassTree.append mass11_0 (MassTree.append mass11_1 mass11_2))
end Inaba13.Fast
