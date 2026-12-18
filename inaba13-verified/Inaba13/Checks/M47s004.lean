import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1951
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass47_4_192 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42914 3 := .batch 42914 3 (by decide +kernel)
theorem mass47_4_195 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42929 3 := .batch 42929 3 (by decide +kernel)
theorem mass47_4_198 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42944 3 := .batch 42944 3 (by decide +kernel)
theorem mass47_4_201 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42959 3 := .batch 42959 3 (by decide +kernel)
theorem mass47_4_204 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42974 3 := .batch 42974 3 (by decide +kernel)
theorem mass47_4_207 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42989 3 := .batch 42989 3 (by decide +kernel)
theorem mass47_4_210 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43004 3 := .batch 43004 3 (by decide +kernel)
theorem mass47_4_213 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43019 3 := .batch 43019 3 (by decide +kernel)
theorem mass47_4_216 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43034 3 := .batch 43034 3 (by decide +kernel)
theorem mass47_4_219 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43049 3 := .batch 43049 3 (by decide +kernel)
theorem mass47_4_222 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43064 3 := .batch 43064 3 (by decide +kernel)
theorem mass47_4_225 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43079 3 := .batch 43079 3 (by decide +kernel)
theorem mass47_4_228 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43094 3 := .batch 43094 3 (by decide +kernel)
theorem mass47_4_231 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43109 3 := .batch 43109 3 (by decide +kernel)
theorem mass47_4_234 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43124 3 := .batch 43124 3 (by decide +kernel)
theorem mass47_4_237 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 43139 3 := .batch 43139 3 (by decide +kernel)
theorem mass47_4 : MassTree weights4 912 5 rx1951 ry1951 3902 39697777400 42914 48 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass47_4_192 mass47_4_195) (MassTree.append mass47_4_198 mass47_4_201)) (MassTree.append (MassTree.append mass47_4_204 mass47_4_207) (MassTree.append mass47_4_210 mass47_4_213))) (MassTree.append (MassTree.append (MassTree.append mass47_4_216 mass47_4_219) (MassTree.append mass47_4_222 mass47_4_225)) (MassTree.append (MassTree.append mass47_4_228 mass47_4_231) (MassTree.append mass47_4_234 mass47_4_237))))
end Inaba13.Fast
