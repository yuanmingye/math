import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_3_144 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42674 3 := .batch 42674 3 (by decide +kernel)
theorem mass47_3_147 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42689 3 := .batch 42689 3 (by decide +kernel)
theorem mass47_3_150 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42704 3 := .batch 42704 3 (by decide +kernel)
theorem mass47_3_153 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42719 3 := .batch 42719 3 (by decide +kernel)
theorem mass47_3_156 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42734 3 := .batch 42734 3 (by decide +kernel)
theorem mass47_3_159 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42749 3 := .batch 42749 3 (by decide +kernel)
theorem mass47_3_162 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42764 3 := .batch 42764 3 (by decide +kernel)
theorem mass47_3_165 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42779 3 := .batch 42779 3 (by decide +kernel)
theorem mass47_3_168 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42794 3 := .batch 42794 3 (by decide +kernel)
theorem mass47_3_171 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42809 3 := .batch 42809 3 (by decide +kernel)
theorem mass47_3_174 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42824 3 := .batch 42824 3 (by decide +kernel)
theorem mass47_3_177 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42839 3 := .batch 42839 3 (by decide +kernel)
theorem mass47_3_180 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42854 3 := .batch 42854 3 (by decide +kernel)
theorem mass47_3_183 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42869 3 := .batch 42869 3 (by decide +kernel)
theorem mass47_3_186 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42884 3 := .batch 42884 3 (by decide +kernel)
theorem mass47_3_189 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42899 3 := .batch 42899 3 (by decide +kernel)
theorem mass47_3 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42674 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_3_144 mass47_3_147) (MassTree.append mass47_3_150 mass47_3_153)) (MassTree.append (MassTree.append mass47_3_156 mass47_3_159) (MassTree.append mass47_3_162 mass47_3_165))) (MassTree.append (MassTree.append (MassTree.append mass47_3_168 mass47_3_171) (MassTree.append mass47_3_174 mass47_3_177)) (MassTree.append (MassTree.append mass47_3_180 mass47_3_183) (MassTree.append mass47_3_186 mass47_3_189))))
end Inaba13.Fast
