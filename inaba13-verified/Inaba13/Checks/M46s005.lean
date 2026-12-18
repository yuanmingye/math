import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_5_240 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41330 3 := .batch 41330 3 (by decide +kernel)
theorem mass46_5_243 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41345 3 := .batch 41345 3 (by decide +kernel)
theorem mass46_5_246 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41360 3 := .batch 41360 3 (by decide +kernel)
theorem mass46_5_249 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41375 3 := .batch 41375 3 (by decide +kernel)
theorem mass46_5_252 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41390 3 := .batch 41390 3 (by decide +kernel)
theorem mass46_5_255 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41405 3 := .batch 41405 3 (by decide +kernel)
theorem mass46_5_258 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41420 3 := .batch 41420 3 (by decide +kernel)
theorem mass46_5_261 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41435 3 := .batch 41435 3 (by decide +kernel)
theorem mass46_5_264 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41450 3 := .batch 41450 3 (by decide +kernel)
theorem mass46_5_267 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41465 3 := .batch 41465 3 (by decide +kernel)
theorem mass46_5_270 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41480 3 := .batch 41480 3 (by decide +kernel)
theorem mass46_5_273 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41495 3 := .batch 41495 3 (by decide +kernel)
theorem mass46_5_276 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41510 3 := .batch 41510 3 (by decide +kernel)
theorem mass46_5_279 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41525 3 := .batch 41525 3 (by decide +kernel)
theorem mass46_5_282 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41540 3 := .batch 41540 3 (by decide +kernel)
theorem mass46_5_285 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41555 3 := .batch 41555 3 (by decide +kernel)
theorem mass46_5 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41330 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_5_240 mass46_5_243) (MassTree.append mass46_5_246 mass46_5_249)) (MassTree.append (MassTree.append mass46_5_252 mass46_5_255) (MassTree.append mass46_5_258 mass46_5_261))) (MassTree.append (MassTree.append (MassTree.append mass46_5_264 mass46_5_267) (MassTree.append mass46_5_270 mass46_5_273)) (MassTree.append (MassTree.append mass46_5_276 mass46_5_279) (MassTree.append mass46_5_282 mass46_5_285))))
end Inaba13.Fast
