import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1545
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass42_0_0 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32834 4 := .batch 32834 4 (by decide +kernel)
theorem mass42_0_4 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32854 4 := .batch 32854 4 (by decide +kernel)
theorem mass42_0_8 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32874 4 := .batch 32874 4 (by decide +kernel)
theorem mass42_0_12 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32894 4 := .batch 32894 4 (by decide +kernel)
theorem mass42_0_16 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32914 4 := .batch 32914 4 (by decide +kernel)
theorem mass42_0_20 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32934 4 := .batch 32934 4 (by decide +kernel)
theorem mass42_0_24 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32954 4 := .batch 32954 4 (by decide +kernel)
theorem mass42_0_28 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32974 4 := .batch 32974 4 (by decide +kernel)
theorem mass42_0_32 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32994 4 := .batch 32994 4 (by decide +kernel)
theorem mass42_0_36 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33014 4 := .batch 33014 4 (by decide +kernel)
theorem mass42_0_40 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33034 4 := .batch 33034 4 (by decide +kernel)
theorem mass42_0_44 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33054 4 := .batch 33054 4 (by decide +kernel)
theorem mass42_0_48 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33074 4 := .batch 33074 4 (by decide +kernel)
theorem mass42_0_52 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33094 4 := .batch 33094 4 (by decide +kernel)
theorem mass42_0_56 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 33114 4 := .batch 33114 4 (by decide +kernel)
theorem mass42_0 : MassTree weights4 912 5 rx1545 ry1545 3090 31436733000 32834 60 :=
  (MassTree.append (MassTree.append (MassTree.append mass42_0_0 (MassTree.append mass42_0_4 mass42_0_8)) (MassTree.append (MassTree.append mass42_0_12 mass42_0_16) (MassTree.append mass42_0_20 mass42_0_24))) (MassTree.append (MassTree.append (MassTree.append mass42_0_28 mass42_0_32) (MassTree.append mass42_0_36 mass42_0_40)) (MassTree.append (MassTree.append mass42_0_44 mass42_0_48) (MassTree.append mass42_0_52 mass42_0_56))))
end Inaba13.Fast
