import Inaba13.Checks.M27s000
import Inaba13.Checks.M27s001
import Inaba13.Checks.M27s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums27 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7489 278 :=
  (MassTree.append mass27_0 (MassTree.append mass27_1 mass27_2))
end Inaba13.Fast
