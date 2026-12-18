import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_2_96 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42434 3 := .batch 42434 3 (by decide +kernel)
theorem mass47_2_99 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42449 3 := .batch 42449 3 (by decide +kernel)
theorem mass47_2_102 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42464 3 := .batch 42464 3 (by decide +kernel)
theorem mass47_2_105 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42479 3 := .batch 42479 3 (by decide +kernel)
theorem mass47_2_108 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42494 3 := .batch 42494 3 (by decide +kernel)
theorem mass47_2_111 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42509 3 := .batch 42509 3 (by decide +kernel)
theorem mass47_2_114 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42524 3 := .batch 42524 3 (by decide +kernel)
theorem mass47_2_117 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42539 3 := .batch 42539 3 (by decide +kernel)
theorem mass47_2_120 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42554 3 := .batch 42554 3 (by decide +kernel)
theorem mass47_2_123 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42569 3 := .batch 42569 3 (by decide +kernel)
theorem mass47_2_126 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42584 3 := .batch 42584 3 (by decide +kernel)
theorem mass47_2_129 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42599 3 := .batch 42599 3 (by decide +kernel)
theorem mass47_2_132 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42614 3 := .batch 42614 3 (by decide +kernel)
theorem mass47_2_135 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42629 3 := .batch 42629 3 (by decide +kernel)
theorem mass47_2_138 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42644 3 := .batch 42644 3 (by decide +kernel)
theorem mass47_2_141 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42659 3 := .batch 42659 3 (by decide +kernel)
theorem mass47_2 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42434 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_2_96 mass47_2_99) (MassTree.append mass47_2_102 mass47_2_105)) (MassTree.append (MassTree.append mass47_2_108 mass47_2_111) (MassTree.append mass47_2_114 mass47_2_117))) (MassTree.append (MassTree.append (MassTree.append mass47_2_120 mass47_2_123) (MassTree.append mass47_2_126 mass47_2_129)) (MassTree.append (MassTree.append mass47_2_132 mass47_2_135) (MassTree.append mass47_2_138 mass47_2_141))))
end Inaba13.Fast
