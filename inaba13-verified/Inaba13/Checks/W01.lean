import Inaba13.Checks.W01s000
import Inaba13.Checks.W01s001
import Inaba13.Checks.W01s002
import Inaba13.Checks.W01s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def weights1 : Nat → Nat :=
  (join 1684824 (join 806620 W01s000.tab W01s001.tab) (join 2688390 W01s002.tab W01s003.tab))
theorem weights1_valid : Certified 2560 254 weights1 :=
  (Certified.fork 1684824 (Certified.fork 806620 W01s000.tab_valid W01s001.tab_valid) (Certified.fork 2688390 W01s002.tab_valid W01s003.tab_valid))
end Inaba13.Fast
