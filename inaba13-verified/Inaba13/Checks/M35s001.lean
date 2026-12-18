import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R976
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass35_1_96 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20546 6 := .batch 20546 6 (by decide +kernel)
theorem mass35_1_102 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20576 6 := .batch 20576 6 (by decide +kernel)
theorem mass35_1_108 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20606 6 := .batch 20606 6 (by decide +kernel)
theorem mass35_1_114 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20636 6 := .batch 20636 6 (by decide +kernel)
theorem mass35_1_120 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20666 6 := .batch 20666 6 (by decide +kernel)
theorem mass35_1_126 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20696 6 := .batch 20696 6 (by decide +kernel)
theorem mass35_1_132 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20726 6 := .batch 20726 6 (by decide +kernel)
theorem mass35_1_138 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20756 6 := .batch 20756 6 (by decide +kernel)
theorem mass35_1_144 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20786 6 := .batch 20786 6 (by decide +kernel)
theorem mass35_1_150 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20816 6 := .batch 20816 6 (by decide +kernel)
theorem mass35_1_156 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20846 6 := .batch 20846 6 (by decide +kernel)
theorem mass35_1_162 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20876 6 := .batch 20876 6 (by decide +kernel)
theorem mass35_1_168 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20906 6 := .batch 20906 6 (by decide +kernel)
theorem mass35_1_174 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20936 6 := .batch 20936 6 (by decide +kernel)
theorem mass35_1_180 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20966 6 := .batch 20966 6 (by decide +kernel)
theorem mass35_1_186 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20996 6 := .batch 20996 6 (by decide +kernel)
theorem mass35_1 : MassTree weights4 912 5 rx976 ry976 1952 19859062400 20546 96 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass35_1_96 mass35_1_102) (MassTree.append mass35_1_108 mass35_1_114)) (MassTree.append (MassTree.append mass35_1_120 mass35_1_126) (MassTree.append mass35_1_132 mass35_1_138))) (MassTree.append (MassTree.append (MassTree.append mass35_1_144 mass35_1_150) (MassTree.append mass35_1_156 mass35_1_162)) (MassTree.append (MassTree.append mass35_1_168 mass35_1_174) (MassTree.append mass35_1_180 mass35_1_186))))
end Inaba13.Fast
