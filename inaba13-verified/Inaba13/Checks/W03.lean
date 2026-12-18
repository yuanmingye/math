import Inaba13.Checks.W03s000
import Inaba13.Checks.W03s001
import Inaba13.Checks.W03s002
import Inaba13.Checks.W03s003
import Inaba13.Checks.W03s004
import Inaba13.Checks.W03s005
import Inaba13.Checks.W03s006
import Inaba13.Checks.W03s007
import Inaba13.Checks.W03s008
import Inaba13.Checks.W03s009
import Inaba13.Checks.W03s010
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
def weights3 : Nat → Nat :=
  (join 191359 (join 120639 (join 84863 W03s000.tab W03s001.tab) (join 147413 W03s002.tab (join 170709 W03s003.tab W03s004.tab))) (join 243093 (join 209663 W03s005.tab (join 226453 W03s006.tab W03s007.tab)) (join 263061 W03s008.tab (join 289535 W03s009.tab W03s010.tab))))
theorem weights3_valid : Certified 832 394 weights3 :=
  (Certified.fork 191359 (Certified.fork 120639 (Certified.fork 84863 W03s000.tab_valid W03s001.tab_valid) (Certified.fork 147413 W03s002.tab_valid (Certified.fork 170709 W03s003.tab_valid W03s004.tab_valid))) (Certified.fork 243093 (Certified.fork 209663 W03s005.tab_valid (Certified.fork 226453 W03s006.tab_valid W03s007.tab_valid)) (Certified.fork 263061 W03s008.tab_valid (Certified.fork 289535 W03s009.tab_valid W03s010.tab_valid))))
end Inaba13.Fast
