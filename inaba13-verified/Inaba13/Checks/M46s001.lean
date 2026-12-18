import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_1_48 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40370 3 := .batch 40370 3 (by decide +kernel)
theorem mass46_1_51 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40385 3 := .batch 40385 3 (by decide +kernel)
theorem mass46_1_54 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40400 3 := .batch 40400 3 (by decide +kernel)
theorem mass46_1_57 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40415 3 := .batch 40415 3 (by decide +kernel)
theorem mass46_1_60 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40430 3 := .batch 40430 3 (by decide +kernel)
theorem mass46_1_63 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40445 3 := .batch 40445 3 (by decide +kernel)
theorem mass46_1_66 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40460 3 := .batch 40460 3 (by decide +kernel)
theorem mass46_1_69 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40475 3 := .batch 40475 3 (by decide +kernel)
theorem mass46_1_72 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40490 3 := .batch 40490 3 (by decide +kernel)
theorem mass46_1_75 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40505 3 := .batch 40505 3 (by decide +kernel)
theorem mass46_1_78 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40520 3 := .batch 40520 3 (by decide +kernel)
theorem mass46_1_81 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40535 3 := .batch 40535 3 (by decide +kernel)
theorem mass46_1_84 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40550 3 := .batch 40550 3 (by decide +kernel)
theorem mass46_1_87 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40565 3 := .batch 40565 3 (by decide +kernel)
theorem mass46_1_90 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40580 3 := .batch 40580 3 (by decide +kernel)
theorem mass46_1_93 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40595 3 := .batch 40595 3 (by decide +kernel)
theorem mass46_1 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40370 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_1_48 mass46_1_51) (MassTree.append mass46_1_54 mass46_1_57)) (MassTree.append (MassTree.append mass46_1_60 mass46_1_63) (MassTree.append mass46_1_66 mass46_1_69))) (MassTree.append (MassTree.append (MassTree.append mass46_1_72 mass46_1_75) (MassTree.append mass46_1_78 mass46_1_81)) (MassTree.append (MassTree.append mass46_1_84 mass46_1_87) (MassTree.append mass46_1_90 mass46_1_93))))
end Inaba13.Fast
