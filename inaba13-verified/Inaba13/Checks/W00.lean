import Inaba13.Checks.W00s000
import Inaba13.Checks.W00s001
import Inaba13.Checks.W00s002
import Inaba13.Checks.W00s003
import Inaba13.Checks.W00s004
import Inaba13.Checks.W00s005
import Inaba13.Checks.W00s006
import Inaba13.Checks.W00s007
import Inaba13.Checks.W00s008
import Inaba13.Checks.W00s009
import Inaba13.Checks.W00s010
import Inaba13.Checks.W00s011
import Inaba13.Checks.W00s012
import Inaba13.Checks.W00s013
import Inaba13.Checks.W00s014
import Inaba13.Checks.W00s015
import Inaba13.Checks.W00s016
import Inaba13.Checks.W00s017
import Inaba13.Checks.W00s018
import Inaba13.Checks.W00s019
import Inaba13.Checks.W00s020
import Inaba13.Checks.W00s021
import Inaba13.Checks.W00s022
import Inaba13.Checks.W00s023
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def weights0 : Nat → Nat :=
  (join 434411 (join 306431 (join 215381 (join 124031 W00s000.tab (join 176319 W00s001.tab W00s002.tab)) (join 249429 W00s003.tab (join 279679 W00s004.tab W00s005.tab))) (join 375893 (join 330901 W00s006.tab (join 354005 W00s007.tab W00s008.tab)) (join 396565 W00s009.tab (join 416021 W00s010.tab W00s011.tab)))) (join 537771 (join 486399 (join 452501 W00s012.tab (join 469525 W00s013.tab W00s014.tab)) (join 502357 W00s015.tab (join 519381 W00s016.tab W00s017.tab))) (join 609365 (join 559359 W00s018.tab (join 582463 W00s019.tab W00s020.tab)) (join 644629 W00s021.tab (join 706495 W00s022.tab W00s023.tab)))))
theorem weights0_valid : Certified 1216 248 weights0 :=
  (Certified.fork 434411 (Certified.fork 306431 (Certified.fork 215381 (Certified.fork 124031 W00s000.tab_valid (Certified.fork 176319 W00s001.tab_valid W00s002.tab_valid)) (Certified.fork 249429 W00s003.tab_valid (Certified.fork 279679 W00s004.tab_valid W00s005.tab_valid))) (Certified.fork 375893 (Certified.fork 330901 W00s006.tab_valid (Certified.fork 354005 W00s007.tab_valid W00s008.tab_valid)) (Certified.fork 396565 W00s009.tab_valid (Certified.fork 416021 W00s010.tab_valid W00s011.tab_valid)))) (Certified.fork 537771 (Certified.fork 486399 (Certified.fork 452501 W00s012.tab_valid (Certified.fork 469525 W00s013.tab_valid W00s014.tab_valid)) (Certified.fork 502357 W00s015.tab_valid (Certified.fork 519381 W00s016.tab_valid W00s017.tab_valid))) (Certified.fork 609365 (Certified.fork 559359 W00s018.tab_valid (Certified.fork 582463 W00s019.tab_valid W00s020.tab_valid)) (Certified.fork 644629 W00s021.tab_valid (Certified.fork 706495 W00s022.tab_valid W00s023.tab_valid)))))
end Inaba13.Fast
