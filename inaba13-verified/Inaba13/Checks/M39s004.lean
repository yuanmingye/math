import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_4_288 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28802 4 := .batch 28802 4 (by decide +kernel)
theorem mass39_4_292 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28822 4 := .batch 28822 4 (by decide +kernel)
theorem mass39_4_296 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28842 4 := .batch 28842 4 (by decide +kernel)
theorem mass39_4_300 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28862 4 := .batch 28862 4 (by decide +kernel)
theorem mass39_4_304 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28882 4 := .batch 28882 4 (by decide +kernel)
theorem mass39_4_308 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28902 4 := .batch 28902 4 (by decide +kernel)
theorem mass39_4_312 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28922 4 := .batch 28922 4 (by decide +kernel)
theorem mass39_4_316 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28942 4 := .batch 28942 4 (by decide +kernel)
theorem mass39_4_320 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28962 4 := .batch 28962 4 (by decide +kernel)
theorem mass39_4_324 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28982 4 := .batch 28982 4 (by decide +kernel)
theorem mass39_4_328 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29002 4 := .batch 29002 4 (by decide +kernel)
theorem mass39_4_332 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29022 4 := .batch 29022 4 (by decide +kernel)
theorem mass39_4_336 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29042 4 := .batch 29042 4 (by decide +kernel)
theorem mass39_4_340 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29062 4 := .batch 29062 4 (by decide +kernel)
theorem mass39_4_344 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29082 4 := .batch 29082 4 (by decide +kernel)
theorem mass39_4_348 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29102 4 := .batch 29102 4 (by decide +kernel)
theorem mass39_4_352 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29122 4 := .batch 29122 4 (by decide +kernel)
theorem mass39_4_356 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 29142 4 := .batch 29142 4 (by decide +kernel)
theorem mass39_4 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28802 72 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass39_4_288 mass39_4_292) (MassTree.append mass39_4_296 mass39_4_300)) (MassTree.append (MassTree.append mass39_4_304 mass39_4_308) (MassTree.append mass39_4_312 (MassTree.append mass39_4_316 mass39_4_320)))) (MassTree.append (MassTree.append (MassTree.append mass39_4_324 mass39_4_328) (MassTree.append mass39_4_332 mass39_4_336)) (MassTree.append (MassTree.append mass39_4_340 mass39_4_344) (MassTree.append mass39_4_348 (MassTree.append mass39_4_352 mass39_4_356)))))
end Inaba13.Fast
