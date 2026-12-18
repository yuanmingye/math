import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R894
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass34_0_0 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18242 6 := .batch 18242 6 (by decide +kernel)
theorem mass34_0_6 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18272 6 := .batch 18272 6 (by decide +kernel)
theorem mass34_0_12 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18302 6 := .batch 18302 6 (by decide +kernel)
theorem mass34_0_18 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18332 6 := .batch 18332 6 (by decide +kernel)
theorem mass34_0_24 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18362 6 := .batch 18362 6 (by decide +kernel)
theorem mass34_0_30 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18392 6 := .batch 18392 6 (by decide +kernel)
theorem mass34_0_36 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18422 6 := .batch 18422 6 (by decide +kernel)
theorem mass34_0_42 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18452 6 := .batch 18452 6 (by decide +kernel)
theorem mass34_0_48 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18482 6 := .batch 18482 6 (by decide +kernel)
theorem mass34_0_54 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18512 6 := .batch 18512 6 (by decide +kernel)
theorem mass34_0_60 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18542 6 := .batch 18542 6 (by decide +kernel)
theorem mass34_0_66 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18572 6 := .batch 18572 6 (by decide +kernel)
theorem mass34_0_72 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18602 6 := .batch 18602 6 (by decide +kernel)
theorem mass34_0_78 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18632 6 := .batch 18632 6 (by decide +kernel)
theorem mass34_0_84 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18662 6 := .batch 18662 6 (by decide +kernel)
theorem mass34_0_90 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18692 6 := .batch 18692 6 (by decide +kernel)
theorem mass34_0_96 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18722 6 := .batch 18722 6 (by decide +kernel)
theorem mass34_0 : MassTree weights4 912 5 rx894 ry894 1788 18190575600 18242 102 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass34_0_0 mass34_0_6) (MassTree.append mass34_0_12 mass34_0_18)) (MassTree.append (MassTree.append mass34_0_24 mass34_0_30) (MassTree.append mass34_0_36 mass34_0_42))) (MassTree.append (MassTree.append (MassTree.append mass34_0_48 mass34_0_54) (MassTree.append mass34_0_60 mass34_0_66)) (MassTree.append (MassTree.append mass34_0_72 mass34_0_78) (MassTree.append mass34_0_84 (MassTree.append mass34_0_90 mass34_0_96)))))
end Inaba13.Fast
