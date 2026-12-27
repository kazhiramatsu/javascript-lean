import Test262Identifier
import Test262Reflexivity

open JsProof.Test262

#print axioms JsProof.Test262.Identifier.read_iff
#print axioms JsProof.Test262.Identifier.source
#print axioms JsProof.Test262.Identifier.no_continuation

example : Identifier.read 'g' ['e', 't', ':'] = some ("get",false,[':']) := by kernel_rfl
example : Identifier.read '\\' ['u','0','0','6','7','e','t',':'] = some ("get",true,[':']) :=
  by kernel_rfl
example : Identifier.read 'a' ['b','\\','u','Z','Z','Z','Z'] = none := by kernel_rfl
example : Identifier.read 'a' [Char.ofNat 206, Char.ofNat 177] = none := by kernel_rfl
