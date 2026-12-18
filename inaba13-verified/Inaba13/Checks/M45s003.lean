import Inaba13.MassTree
import Inaba13.Checks.W04
import Inaba13.Checks.R1788
open Inaba13.Fast
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Inaba13.Fast
theorem mass45_3_153 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39071 3 := .batch 39071 3 (by decide +kernel)
theorem mass45_3_156 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39086 3 := .batch 39086 3 (by decide +kernel)
theorem mass45_3_159 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39101 3 := .batch 39101 3 (by decide +kernel)
theorem mass45_3_162 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39116 3 := .batch 39116 3 (by decide +kernel)
theorem mass45_3_165 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39131 3 := .batch 39131 3 (by decide +kernel)
theorem mass45_3_168 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39146 3 := .batch 39146 3 (by decide +kernel)
theorem mass45_3_171 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39161 3 := .batch 39161 3 (by decide +kernel)
theorem mass45_3_174 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39176 3 := .batch 39176 3 (by decide +kernel)
theorem mass45_3_177 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39191 3 := .batch 39191 3 (by decide +kernel)
theorem mass45_3_180 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39206 3 := .batch 39206 3 (by decide +kernel)
theorem mass45_3_183 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39221 3 := .batch 39221 3 (by decide +kernel)
theorem mass45_3_186 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39236 3 := .batch 39236 3 (by decide +kernel)
theorem mass45_3_189 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39251 3 := .batch 39251 3 (by decide +kernel)
theorem mass45_3_192 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39266 3 := .batch 39266 3 (by decide +kernel)
theorem mass45_3_195 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39281 3 := .batch 39281 3 (by decide +kernel)
theorem mass45_3_198 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39296 3 := .batch 39296 3 (by decide +kernel)
theorem mass45_3_201 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39311 3 := .batch 39311 3 (by decide +kernel)
theorem mass45_3 : MassTree weights4 912 5 rx1788 ry1788 3576 36381151200 39071 51 :=
  (MassTree.append (MassTree.append (MassTree.append (MassTree.append mass45_3_153 mass45_3_156) (MassTree.append mass45_3_159 mass45_3_162)) (MassTree.append (MassTree.append mass45_3_165 mass45_3_168) (MassTree.append mass45_3_171 mass45_3_174))) (MassTree.append (MassTree.append (MassTree.append mass45_3_177 mass45_3_180) (MassTree.append mass45_3_183 mass45_3_186)) (MassTree.append (MassTree.append mass45_3_189 mass45_3_192) (MassTree.append mass45_3_195 (MassTree.append mass45_3_198 mass45_3_201)))))
end Inaba13.Fast
