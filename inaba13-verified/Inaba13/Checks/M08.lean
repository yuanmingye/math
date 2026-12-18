import Inaba13.Checks.M08s000
import Inaba13.Checks.M08s001
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums8 : MassTree weights0 1216 1 rx485 ry485 970 9830465000 1872 317 :=
  (MassTree.append mass8_0 mass8_1)
end Inaba13.Fast
