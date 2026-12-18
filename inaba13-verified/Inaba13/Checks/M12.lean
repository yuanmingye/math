import Inaba13.Checks.M12s000
import Inaba13.Checks.M12s001
import Inaba13.Checks.M12s002
import Inaba13.Checks.M12s003
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums12 : MassTree weights0 1216 1 rx781 ry781 1562 15830089000 3161 366 :=
  (MassTree.append (MassTree.append mass12_0 mass12_1) (MassTree.append mass12_2 mass12_3))
end Inaba13.Fast
