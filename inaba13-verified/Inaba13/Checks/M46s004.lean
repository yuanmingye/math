import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_4_192 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41090 3 := .batch 41090 3 (by decide +kernel)
theorem mass46_4_195 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41105 3 := .batch 41105 3 (by decide +kernel)
theorem mass46_4_198 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41120 3 := .batch 41120 3 (by decide +kernel)
theorem mass46_4_201 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41135 3 := .batch 41135 3 (by decide +kernel)
theorem mass46_4_204 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41150 3 := .batch 41150 3 (by decide +kernel)
theorem mass46_4_207 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41165 3 := .batch 41165 3 (by decide +kernel)
theorem mass46_4_210 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41180 3 := .batch 41180 3 (by decide +kernel)
theorem mass46_4_213 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41195 3 := .batch 41195 3 (by decide +kernel)
theorem mass46_4_216 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41210 3 := .batch 41210 3 (by decide +kernel)
theorem mass46_4_219 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41225 3 := .batch 41225 3 (by decide +kernel)
theorem mass46_4_222 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41240 3 := .batch 41240 3 (by decide +kernel)
theorem mass46_4_225 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41255 3 := .batch 41255 3 (by decide +kernel)
theorem mass46_4_228 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41270 3 := .batch 41270 3 (by decide +kernel)
theorem mass46_4_231 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41285 3 := .batch 41285 3 (by decide +kernel)
theorem mass46_4_234 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41300 3 := .batch 41300 3 (by decide +kernel)
theorem mass46_4_237 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41315 3 := .batch 41315 3 (by decide +kernel)
theorem mass46_4 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41090 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_4_192 mass46_4_195) (MassTree.append mass46_4_198 mass46_4_201)) (MassTree.append (MassTree.append mass46_4_204 mass46_4_207) (MassTree.append mass46_4_210 mass46_4_213))) (MassTree.append (MassTree.append (MassTree.append mass46_4_216 mass46_4_219) (MassTree.append mass46_4_222 mass46_4_225)) (MassTree.append (MassTree.append mass46_4_228 mass46_4_231) (MassTree.append mass46_4_234 mass46_4_237))))
end Inaba13.Fast
