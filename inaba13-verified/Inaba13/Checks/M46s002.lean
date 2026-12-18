import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_2_96 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40610 3 := .batch 40610 3 (by decide +kernel)
theorem mass46_2_99 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40625 3 := .batch 40625 3 (by decide +kernel)
theorem mass46_2_102 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40640 3 := .batch 40640 3 (by decide +kernel)
theorem mass46_2_105 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40655 3 := .batch 40655 3 (by decide +kernel)
theorem mass46_2_108 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40670 3 := .batch 40670 3 (by decide +kernel)
theorem mass46_2_111 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40685 3 := .batch 40685 3 (by decide +kernel)
theorem mass46_2_114 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40700 3 := .batch 40700 3 (by decide +kernel)
theorem mass46_2_117 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40715 3 := .batch 40715 3 (by decide +kernel)
theorem mass46_2_120 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40730 3 := .batch 40730 3 (by decide +kernel)
theorem mass46_2_123 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40745 3 := .batch 40745 3 (by decide +kernel)
theorem mass46_2_126 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40760 3 := .batch 40760 3 (by decide +kernel)
theorem mass46_2_129 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40775 3 := .batch 40775 3 (by decide +kernel)
theorem mass46_2_132 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40790 3 := .batch 40790 3 (by decide +kernel)
theorem mass46_2_135 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40805 3 := .batch 40805 3 (by decide +kernel)
theorem mass46_2_138 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40820 3 := .batch 40820 3 (by decide +kernel)
theorem mass46_2_141 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40835 3 := .batch 40835 3 (by decide +kernel)
theorem mass46_2 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40610 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_2_96 mass46_2_99) (MassTree.append mass46_2_102 mass46_2_105)) (MassTree.append (MassTree.append mass46_2_108 mass46_2_111) (MassTree.append mass46_2_114 mass46_2_117))) (MassTree.append (MassTree.append (MassTree.append mass46_2_120 mass46_2_123) (MassTree.append mass46_2_126 mass46_2_129)) (MassTree.append (MassTree.append mass46_2_132 mass46_2_135) (MassTree.append mass46_2_138 mass46_2_141))))
end Inaba13.Fast
