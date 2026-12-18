import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1870
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass46_3_144 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40850 3 := .batch 40850 3 (by decide +kernel)
theorem mass46_3_147 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40865 3 := .batch 40865 3 (by decide +kernel)
theorem mass46_3_150 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40880 3 := .batch 40880 3 (by decide +kernel)
theorem mass46_3_153 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40895 3 := .batch 40895 3 (by decide +kernel)
theorem mass46_3_156 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40910 3 := .batch 40910 3 (by decide +kernel)
theorem mass46_3_159 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40925 3 := .batch 40925 3 (by decide +kernel)
theorem mass46_3_162 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40940 3 := .batch 40940 3 (by decide +kernel)
theorem mass46_3_165 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40955 3 := .batch 40955 3 (by decide +kernel)
theorem mass46_3_168 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40970 3 := .batch 40970 3 (by decide +kernel)
theorem mass46_3_171 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40985 3 := .batch 40985 3 (by decide +kernel)
theorem mass46_3_174 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41000 3 := .batch 41000 3 (by decide +kernel)
theorem mass46_3_177 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41015 3 := .batch 41015 3 (by decide +kernel)
theorem mass46_3_180 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41030 3 := .batch 41030 3 (by decide +kernel)
theorem mass46_3_183 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41045 3 := .batch 41045 3 (by decide +kernel)
theorem mass46_3_186 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41060 3 := .batch 41060 3 (by decide +kernel)
theorem mass46_3_189 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 41075 3 := .batch 41075 3 (by decide +kernel)
theorem mass46_3 : MassTree weights4 912 5 rx1870 ry1870 3740 38049638000 40850 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass46_3_144 mass46_3_147) (MassTree.append mass46_3_150 mass46_3_153)) (MassTree.append (MassTree.append mass46_3_156 mass46_3_159) (MassTree.append mass46_3_162 mass46_3_165))) (MassTree.append (MassTree.append (MassTree.append mass46_3_168 mass46_3_171) (MassTree.append mass46_3_174 mass46_3_177)) (MassTree.append (MassTree.append mass46_3_180 mass46_3_183) (MassTree.append mass46_3_186 mass46_3_189))))
end Inaba13.Fast
