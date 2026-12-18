import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_6_288 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41570 3 := .batch 41570 3 (by decide +kernel)
theorem mass46_6_291 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41585 3 := .batch 41585 3 (by decide +kernel)
theorem mass46_6_294 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41600 3 := .batch 41600 3 (by decide +kernel)
theorem mass46_6_297 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41615 3 := .batch 41615 3 (by decide +kernel)
theorem mass46_6_300 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41630 3 := .batch 41630 3 (by decide +kernel)
theorem mass46_6_303 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41645 3 := .batch 41645 3 (by decide +kernel)
theorem mass46_6_306 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41660 3 := .batch 41660 3 (by decide +kernel)
theorem mass46_6_309 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41675 3 := .batch 41675 3 (by decide +kernel)
theorem mass46_6_312 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41690 3 := .batch 41690 3 (by decide +kernel)
theorem mass46_6_315 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41705 3 := .batch 41705 3 (by decide +kernel)
theorem mass46_6_318 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41720 3 := .batch 41720 3 (by decide +kernel)
theorem mass46_6_321 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41735 3 := .batch 41735 3 (by decide +kernel)
theorem mass46_6_324 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41750 3 := .batch 41750 3 (by decide +kernel)
theorem mass46_6_327 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41765 3 := .batch 41765 3 (by decide +kernel)
theorem mass46_6_330 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41780 3 := .batch 41780 3 (by decide +kernel)
theorem mass46_6_333 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41795 3 := .batch 41795 3 (by decide +kernel)
theorem mass46_6 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41570 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_6_288 mass46_6_291) (MassTree.append mass46_6_294 mass46_6_297)) (MassTree.append (MassTree.append mass46_6_300 mass46_6_303) (MassTree.append mass46_6_306 mass46_6_309))) (MassTree.append (MassTree.append (MassTree.append mass46_6_312 mass46_6_315) (MassTree.append mass46_6_318 mass46_6_321)) (MassTree.append (MassTree.append mass46_6_324 mass46_6_327) (MassTree.append mass46_6_330 mass46_6_333))))
end Inaba13.Fast
