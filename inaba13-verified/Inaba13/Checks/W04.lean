import Inaba13.Checks.W04s000
import Inaba13.Checks.W04s001
import Inaba13.Checks.W04s002
import Inaba13.Checks.W04s003
import Inaba13.Checks.W04s004
import Inaba13.Checks.W04s005
import Inaba13.Checks.W04s006
import Inaba13.Checks.W04s007
import Inaba13.Checks.W04s008
import Inaba13.Checks.W04s009
import Inaba13.Checks.W04s010
import Inaba13.Checks.W04s011
import Inaba13.Checks.W04s012
import Inaba13.Checks.W04s013
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def weights4 : Nat → Nat :=
  (join 248213 (join 161573 (join 93023 W04s000.tab (join 132239 W04s001.tab W04s002.tab)) (join 209759 (join 187109 W04s003.tab W04s004.tab) (join 229823 W04s005.tab W04s006.tab))) (join 300047 (join 265541 W04s007.tab (join 281957 W04s008.tab W04s009.tab)) (join 346709 (join 320261 W04s010.tab W04s011.tab) (join 396719 W04s012.tab W04s013.tab))))
theorem weights4_valid : Certified 912 646 weights4 :=
  (Certified.fork 248213 (Certified.fork 161573 (Certified.fork 93023 W04s000.tab_valid (Certified.fork 132239 W04s001.tab_valid W04s002.tab_valid)) (Certified.fork 209759 (Certified.fork 187109 W04s003.tab_valid W04s004.tab_valid) (Certified.fork 229823 W04s005.tab_valid W04s006.tab_valid))) (Certified.fork 300047 (Certified.fork 265541 W04s007.tab_valid (Certified.fork 281957 W04s008.tab_valid W04s009.tab_valid)) (Certified.fork 346709 (Certified.fork 320261 W04s010.tab_valid W04s011.tab_valid) (Certified.fork 396719 W04s012.tab_valid W04s013.tab_valid))))
end Inaba13.Fast
