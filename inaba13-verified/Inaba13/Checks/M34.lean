import Inaba13.Checks.M34s000
import Inaba13.Checks.M34s001
import Inaba13.Checks.M34s002
import Inaba13.Checks.M34s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums34 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18242 365 :=
  (MassTree.append (MassTree.append mass34_0 mass34_1) (MassTree.append mass34_2 mass34_3))
end Inaba13.Fast
