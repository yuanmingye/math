import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_6_306 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39836 3 := .batch 39836 3 (by decide +kernel)
theorem mass45_6_309 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39851 3 := .batch 39851 3 (by decide +kernel)
theorem mass45_6_312 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39866 3 := .batch 39866 3 (by decide +kernel)
theorem mass45_6_315 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39881 3 := .batch 39881 3 (by decide +kernel)
theorem mass45_6_318 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39896 3 := .batch 39896 3 (by decide +kernel)
theorem mass45_6_321 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39911 3 := .batch 39911 3 (by decide +kernel)
theorem mass45_6_324 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39926 3 := .batch 39926 3 (by decide +kernel)
theorem mass45_6_327 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39941 3 := .batch 39941 3 (by decide +kernel)
theorem mass45_6_330 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39956 3 := .batch 39956 3 (by decide +kernel)
theorem mass45_6_333 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39971 3 := .batch 39971 3 (by decide +kernel)
theorem mass45_6_336 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39986 3 := .batch 39986 3 (by decide +kernel)
theorem mass45_6_339 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40001 3 := .batch 40001 3 (by decide +kernel)
theorem mass45_6_342 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40016 3 := .batch 40016 3 (by decide +kernel)
theorem mass45_6_345 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40031 3 := .batch 40031 3 (by decide +kernel)
theorem mass45_6_348 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40046 3 := .batch 40046 3 (by decide +kernel)
theorem mass45_6_351 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40061 3 := .batch 40061 3 (by decide +kernel)
theorem mass45_6_354 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 40076 3 := .batch 40076 3 (by decide +kernel)
theorem mass45_6 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39836 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_6_306 mass45_6_309) (MassTree.append mass45_6_312 mass45_6_315)) (MassTree.append (MassTree.append mass45_6_318 mass45_6_321) (MassTree.append mass45_6_324 mass45_6_327))) (MassTree.append (MassTree.append (MassTree.append mass45_6_330 mass45_6_333) (MassTree.append mass45_6_336 mass45_6_339)) (MassTree.append (MassTree.append mass45_6_342 mass45_6_345) (MassTree.append mass45_6_348 (MassTree.append mass45_6_351 mass45_6_354)))))
end Inaba13.Fast
