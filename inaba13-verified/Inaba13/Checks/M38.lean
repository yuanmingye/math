import Inaba13.Checks.M38s000
import Inaba13.Checks.M38s001
import Inaba13.Checks.M38s002
import Inaba13.Checks.M38s003
import Inaba13.Checks.M38s004
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums38 : MassTree weights4 912 5 rx1219 ry1219 2438 24803480600 25538 365 :=
  (MassTree.append (MassTree.append mass38_0 mass38_1) (MassTree.append mass38_2 (MassTree.append mass38_3 mass38_4)))
end Inaba13.Fast
