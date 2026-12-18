import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_2_102 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38816 3 := .batch 38816 3 (by decide +kernel)
theorem mass45_2_105 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38831 3 := .batch 38831 3 (by decide +kernel)
theorem mass45_2_108 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38846 3 := .batch 38846 3 (by decide +kernel)
theorem mass45_2_111 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38861 3 := .batch 38861 3 (by decide +kernel)
theorem mass45_2_114 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38876 3 := .batch 38876 3 (by decide +kernel)
theorem mass45_2_117 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38891 3 := .batch 38891 3 (by decide +kernel)
theorem mass45_2_120 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38906 3 := .batch 38906 3 (by decide +kernel)
theorem mass45_2_123 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38921 3 := .batch 38921 3 (by decide +kernel)
theorem mass45_2_126 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38936 3 := .batch 38936 3 (by decide +kernel)
theorem mass45_2_129 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38951 3 := .batch 38951 3 (by decide +kernel)
theorem mass45_2_132 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38966 3 := .batch 38966 3 (by decide +kernel)
theorem mass45_2_135 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38981 3 := .batch 38981 3 (by decide +kernel)
theorem mass45_2_138 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38996 3 := .batch 38996 3 (by decide +kernel)
theorem mass45_2_141 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39011 3 := .batch 39011 3 (by decide +kernel)
theorem mass45_2_144 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39026 3 := .batch 39026 3 (by decide +kernel)
theorem mass45_2_147 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39041 3 := .batch 39041 3 (by decide +kernel)
theorem mass45_2_150 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39056 3 := .batch 39056 3 (by decide +kernel)
theorem mass45_2 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 38816 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_2_102 mass45_2_105) (MassTree.append mass45_2_108 mass45_2_111)) (MassTree.append (MassTree.append mass45_2_114 mass45_2_117) (MassTree.append mass45_2_120 mass45_2_123))) (MassTree.append (MassTree.append (MassTree.append mass45_2_126 mass45_2_129) (MassTree.append mass45_2_132 mass45_2_135)) (MassTree.append (MassTree.append mass45_2_138 mass45_2_141) (MassTree.append mass45_2_144 (MassTree.append mass45_2_147 mass45_2_150)))))
end Inaba13.Fast
