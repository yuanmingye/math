import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R894
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass34_3_306 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19772 6 := .batch 19772 6 (by decide +kernel)
theorem mass34_3_312 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19802 6 := .batch 19802 6 (by decide +kernel)
theorem mass34_3_318 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19832 6 := .batch 19832 6 (by decide +kernel)
theorem mass34_3_324 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19862 6 := .batch 19862 6 (by decide +kernel)
theorem mass34_3_330 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19892 6 := .batch 19892 6 (by decide +kernel)
theorem mass34_3_336 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19922 6 := .batch 19922 6 (by decide +kernel)
theorem mass34_3_342 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19952 6 := .batch 19952 6 (by decide +kernel)
theorem mass34_3_348 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19982 6 := .batch 19982 6 (by decide +kernel)
theorem mass34_3_354 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 20012 6 := .batch 20012 6 (by decide +kernel)
theorem mass34_3_360 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 20042 5 := .batch 20042 5 (by decide +kernel)
theorem mass34_3 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 19772 59 :=
  (MassTree.append (MassTree.append (MassTree.append mass34_3_306 mass34_3_312) (MassTree.append mass34_3_318 (MassTree.append mass34_3_324 mass34_3_330))) (MassTree.append (MassTree.append mass34_3_336 mass34_3_342) (MassTree.append mass34_3_348 (MassTree.append mass34_3_354 mass34_3_360))))
end Inaba13.Fast
