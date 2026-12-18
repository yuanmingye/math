import Inaba13.MassTree
import Inaba13.Checks.W03
import Inaba13.Checks.R920
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass27_1_102 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7795 6 := .batch 7795 6 (by decide +kernel)
theorem mass27_1_108 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7813 6 := .batch 7813 6 (by decide +kernel)
theorem mass27_1_114 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7831 6 := .batch 7831 6 (by decide +kernel)
theorem mass27_1_120 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7849 6 := .batch 7849 6 (by decide +kernel)
theorem mass27_1_126 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7867 6 := .batch 7867 6 (by decide +kernel)
theorem mass27_1_132 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7885 6 := .batch 7885 6 (by decide +kernel)
theorem mass27_1_138 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7903 6 := .batch 7903 6 (by decide +kernel)
theorem mass27_1_144 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7921 6 := .batch 7921 6 (by decide +kernel)
theorem mass27_1_150 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7939 6 := .batch 7939 6 (by decide +kernel)
theorem mass27_1_156 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7957 6 := .batch 7957 6 (by decide +kernel)
theorem mass27_1_162 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7975 6 := .batch 7975 6 (by decide +kernel)
theorem mass27_1_168 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7993 6 := .batch 7993 6 (by decide +kernel)
theorem mass27_1_174 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8011 6 := .batch 8011 6 (by decide +kernel)
theorem mass27_1_180 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8029 6 := .batch 8029 6 (by decide +kernel)
theorem mass27_1_186 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8047 6 := .batch 8047 6 (by decide +kernel)
theorem mass27_1_192 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8065 6 := .batch 8065 6 (by decide +kernel)
theorem mass27_1_198 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 8083 6 := .batch 8083 6 (by decide +kernel)
theorem mass27_1 : MassTree weights3 832 3 rx920 ry920 1840 18719608000 7795 102 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass27_1_102 mass27_1_108) (MassTree.append mass27_1_114 mass27_1_120)) (MassTree.append (MassTree.append mass27_1_126 mass27_1_132) (MassTree.append mass27_1_138 mass27_1_144))) (MassTree.append (MassTree.append (MassTree.append mass27_1_150 mass27_1_156) (MassTree.append mass27_1_162 mass27_1_168)) (MassTree.append (MassTree.append mass27_1_174 mass27_1_180) (MassTree.append mass27_1_186 (MassTree.append mass27_1_192 mass27_1_198)))))
end Inaba13.Fast
