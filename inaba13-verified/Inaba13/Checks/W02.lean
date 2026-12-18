import Inaba13.Checks.W02s000
import Inaba13.Checks.W02s001
import Inaba13.Checks.W02s002
import Inaba13.Checks.W02s003
import Inaba13.Checks.W02s004
import Inaba13.Checks.W02s005
import Inaba13.Checks.W02s006
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def weights2 : Nat → Nat :=
  (join 190018898 (join 59783114 W02s000.tab (join 121857298 W02s001.tab W02s002.tab)) (join 352025555 (join 275656505 W02s003.tab W02s004.tab) (join 436841833 W02s005.tab W02s006.tab)))
theorem weights2_valid : Certified 34200 1513 weights2 :=
  (Certified.fork 190018898 (Certified.fork 59783114 W02s000.tab_valid (Certified.fork 121857298 W02s001.tab_valid W02s002.tab_valid)) (Certified.fork 352025555 (Certified.fork 275656505 W02s003.tab_valid W02s004.tab_valid) (Certified.fork 436841833 W02s005.tab_valid W02s006.tab_valid)))
end Inaba13.Fast
