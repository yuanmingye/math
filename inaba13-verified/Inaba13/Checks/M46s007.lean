import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_7_336 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41810 3 := .batch 41810 3 (by decide +kernel)
theorem mass46_7_339 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41825 3 := .batch 41825 3 (by decide +kernel)
theorem mass46_7_342 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41840 3 := .batch 41840 3 (by decide +kernel)
theorem mass46_7_345 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41855 3 := .batch 41855 3 (by decide +kernel)
theorem mass46_7_348 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41870 3 := .batch 41870 3 (by decide +kernel)
theorem mass46_7_351 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41885 3 := .batch 41885 3 (by decide +kernel)
theorem mass46_7_354 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41900 3 := .batch 41900 3 (by decide +kernel)
theorem mass46_7_357 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41915 3 := .batch 41915 3 (by decide +kernel)
theorem mass46_7_360 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41930 3 := .batch 41930 3 (by decide +kernel)
theorem mass46_7_363 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41945 2 := .batch 41945 2 (by decide +kernel)
theorem mass46_7 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41810 29 :=
  (MassTree.append (MassTree.append (MassTree.append mass46_7_336 mass46_7_339) (MassTree.append mass46_7_342 (MassTree.append mass46_7_345 mass46_7_348))) (MassTree.append (MassTree.append mass46_7_351 mass46_7_354) (MassTree.append mass46_7_357 (MassTree.append mass46_7_360 mass46_7_363))))
end Inaba13.Fast
