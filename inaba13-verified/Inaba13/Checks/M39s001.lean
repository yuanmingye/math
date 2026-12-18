import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1301
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass39_1_72 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27722 4 := .batch 27722 4 (by decide +kernel)
theorem mass39_1_76 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27742 4 := .batch 27742 4 (by decide +kernel)
theorem mass39_1_80 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27762 4 := .batch 27762 4 (by decide +kernel)
theorem mass39_1_84 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27782 4 := .batch 27782 4 (by decide +kernel)
theorem mass39_1_88 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27802 4 := .batch 27802 4 (by decide +kernel)
theorem mass39_1_92 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27822 4 := .batch 27822 4 (by decide +kernel)
theorem mass39_1_96 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27842 4 := .batch 27842 4 (by decide +kernel)
theorem mass39_1_100 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27862 4 := .batch 27862 4 (by decide +kernel)
theorem mass39_1_104 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27882 4 := .batch 27882 4 (by decide +kernel)
theorem mass39_1_108 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27902 4 := .batch 27902 4 (by decide +kernel)
theorem mass39_1_112 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27922 4 := .batch 27922 4 (by decide +kernel)
theorem mass39_1_116 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27942 4 := .batch 27942 4 (by decide +kernel)
theorem mass39_1_120 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27962 4 := .batch 27962 4 (by decide +kernel)
theorem mass39_1_124 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27982 4 := .batch 27982 4 (by decide +kernel)
theorem mass39_1_128 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28002 4 := .batch 28002 4 (by decide +kernel)
theorem mass39_1_132 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28022 4 := .batch 28022 4 (by decide +kernel)
theorem mass39_1_136 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28042 4 := .batch 28042 4 (by decide +kernel)
theorem mass39_1_140 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 28062 4 := .batch 28062 4 (by decide +kernel)
theorem mass39_1 : MassTree weights4 912 5 rx1301 ry1301 2602 26471967400 27722 72 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass39_1_72 mass39_1_76) (MassTree.append mass39_1_80 mass39_1_84)) (MassTree.append (MassTree.append mass39_1_88 mass39_1_92) (MassTree.append mass39_1_96 (MassTree.append mass39_1_100 mass39_1_104)))) (MassTree.append (MassTree.append (MassTree.append mass39_1_108 mass39_1_112) (MassTree.append mass39_1_116 mass39_1_120)) (MassTree.append (MassTree.append mass39_1_124 mass39_1_128) (MassTree.append mass39_1_132 (MassTree.append mass39_1_136 mass39_1_140)))))
end Inaba13.Fast
