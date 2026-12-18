import Inaba13.Checks.M24s000
import Inaba13.Checks.M24s001
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums24 : MassTree weights3 832 3 rx644 ry644 1288 13103725600 4993 278 :=
  (MassTree.append mass24_0 mass24_1)
end Inaba13.Fast
