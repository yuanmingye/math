import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R813
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass33_2_224 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17538 7 := .batch 17538 7 (by decide +kernel)
theorem mass33_2_231 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17573 7 := .batch 17573 7 (by decide +kernel)
theorem mass33_2_238 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17608 7 := .batch 17608 7 (by decide +kernel)
theorem mass33_2_245 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17643 7 := .batch 17643 7 (by decide +kernel)
theorem mass33_2_252 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17678 7 := .batch 17678 7 (by decide +kernel)
theorem mass33_2_259 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17713 7 := .batch 17713 7 (by decide +kernel)
theorem mass33_2_266 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17748 7 := .batch 17748 7 (by decide +kernel)
theorem mass33_2_273 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17783 7 := .batch 17783 7 (by decide +kernel)
theorem mass33_2_280 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17818 7 := .batch 17818 7 (by decide +kernel)
theorem mass33_2_287 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17853 7 := .batch 17853 7 (by decide +kernel)
theorem mass33_2_294 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17888 7 := .batch 17888 7 (by decide +kernel)
theorem mass33_2_301 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17923 7 := .batch 17923 7 (by decide +kernel)
theorem mass33_2_308 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17958 7 := .batch 17958 7 (by decide +kernel)
theorem mass33_2_315 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17993 7 := .batch 17993 7 (by decide +kernel)
theorem mass33_2_322 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18028 7 := .batch 18028 7 (by decide +kernel)
theorem mass33_2_329 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 18063 7 := .batch 18063 7 (by decide +kernel)
theorem mass33_2 : MassTree weights4 912 5 rx813 ry813 1626 16542436200 17538 112 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass33_2_224 mass33_2_231) (MassTree.append mass33_2_238 mass33_2_245)) (MassTree.append (MassTree.append mass33_2_252 mass33_2_259) (MassTree.append mass33_2_266 mass33_2_273))) (MassTree.append (MassTree.append (MassTree.append mass33_2_280 mass33_2_287) (MassTree.append mass33_2_294 mass33_2_301)) (MassTree.append (MassTree.append mass33_2_308 mass33_2_315) (MassTree.append mass33_2_322 mass33_2_329))))
end Inaba13.Fast
