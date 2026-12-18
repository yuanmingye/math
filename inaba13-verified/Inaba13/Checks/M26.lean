import Inaba13.Checks.M26s000
import Inaba13.Checks.M26s001
import Inaba13.Checks.M26s002
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums26 : MassTree weights3 832 3 rx828 ry828 1656 16847647200 6657 278 :=
  (MassTree.append mass26_0 (MassTree.append mass26_1 mass26_2))
end Inaba13.Fast
