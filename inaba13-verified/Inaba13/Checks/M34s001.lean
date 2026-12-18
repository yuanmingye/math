import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R894
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass34_1_102 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18752 6 := .batch 18752 6 (by decide +kernel)
theorem mass34_1_108 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18782 6 := .batch 18782 6 (by decide +kernel)
theorem mass34_1_114 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18812 6 := .batch 18812 6 (by decide +kernel)
theorem mass34_1_120 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18842 6 := .batch 18842 6 (by decide +kernel)
theorem mass34_1_126 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18872 6 := .batch 18872 6 (by decide +kernel)
theorem mass34_1_132 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18902 6 := .batch 18902 6 (by decide +kernel)
theorem mass34_1_138 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18932 6 := .batch 18932 6 (by decide +kernel)
theorem mass34_1_144 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18962 6 := .batch 18962 6 (by decide +kernel)
theorem mass34_1_150 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18992 6 := .batch 18992 6 (by decide +kernel)
theorem mass34_1_156 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19022 6 := .batch 19022 6 (by decide +kernel)
theorem mass34_1_162 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19052 6 := .batch 19052 6 (by decide +kernel)
theorem mass34_1_168 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19082 6 := .batch 19082 6 (by decide +kernel)
theorem mass34_1_174 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19112 6 := .batch 19112 6 (by decide +kernel)
theorem mass34_1_180 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19142 6 := .batch 19142 6 (by decide +kernel)
theorem mass34_1_186 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19172 6 := .batch 19172 6 (by decide +kernel)
theorem mass34_1_192 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19202 6 := .batch 19202 6 (by decide +kernel)
theorem mass34_1_198 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19232 6 := .batch 19232 6 (by decide +kernel)
theorem mass34_1 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18752 102 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass34_1_102 mass34_1_108) (MassTree.append mass34_1_114 mass34_1_120)) (MassTree.append (MassTree.append mass34_1_126 mass34_1_132) (MassTree.append mass34_1_138 mass34_1_144))) (MassTree.append (MassTree.append (MassTree.append mass34_1_150 mass34_1_156) (MassTree.append mass34_1_162 mass34_1_168)) (MassTree.append (MassTree.append mass34_1_174 mass34_1_180) (MassTree.append mass34_1_186 (MassTree.append mass34_1_192 mass34_1_198)))))
end Inaba13.Fast
