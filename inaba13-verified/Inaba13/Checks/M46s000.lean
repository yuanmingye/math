import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_0_0 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40130 3 := .batch 40130 3 (by decide +kernel)
theorem mass46_0_3 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40145 3 := .batch 40145 3 (by decide +kernel)
theorem mass46_0_6 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40160 3 := .batch 40160 3 (by decide +kernel)
theorem mass46_0_9 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40175 3 := .batch 40175 3 (by decide +kernel)
theorem mass46_0_12 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40190 3 := .batch 40190 3 (by decide +kernel)
theorem mass46_0_15 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40205 3 := .batch 40205 3 (by decide +kernel)
theorem mass46_0_18 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40220 3 := .batch 40220 3 (by decide +kernel)
theorem mass46_0_21 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40235 3 := .batch 40235 3 (by decide +kernel)
theorem mass46_0_24 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40250 3 := .batch 40250 3 (by decide +kernel)
theorem mass46_0_27 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40265 3 := .batch 40265 3 (by decide +kernel)
theorem mass46_0_30 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40280 3 := .batch 40280 3 (by decide +kernel)
theorem mass46_0_33 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40295 3 := .batch 40295 3 (by decide +kernel)
theorem mass46_0_36 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40310 3 := .batch 40310 3 (by decide +kernel)
theorem mass46_0_39 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40325 3 := .batch 40325 3 (by decide +kernel)
theorem mass46_0_42 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40340 3 := .batch 40340 3 (by decide +kernel)
theorem mass46_0_45 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40355 3 := .batch 40355 3 (by decide +kernel)
theorem mass46_0 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40130 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_0_0 mass46_0_3) (MassTree.append mass46_0_6 mass46_0_9)) (MassTree.append (MassTree.append mass46_0_12 mass46_0_15) (MassTree.append mass46_0_18 mass46_0_21))) (MassTree.append (MassTree.append (MassTree.append mass46_0_24 mass46_0_27) (MassTree.append mass46_0_30 mass46_0_33)) (MassTree.append (MassTree.append mass46_0_36 mass46_0_39) (MassTree.append mass46_0_42 mass46_0_45))))
end Inaba13.Fast
