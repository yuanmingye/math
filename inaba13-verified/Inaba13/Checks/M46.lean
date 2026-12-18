import Inaba13.Checks.M46s000
import Inaba13.Checks.M46s001
import Inaba13.Checks.M46s002
import Inaba13.Checks.M46s003
import Inaba13.Checks.M46s004
import Inaba13.Checks.M46s005
import Inaba13.Checks.M46s006
import Inaba13.Checks.M46s007
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem sums46 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40130 365 :=
  (MassTree.append (MassTree.append (MassTree.append mass46_0 mass46_1) (MassTree.append mass46_2 mass46_3)) (MassTree.append (MassTree.append mass46_4 mass46_5) (MassTree.append mass46_6 mass46_7)))
end Inaba13.Fast
