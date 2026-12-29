import Test262Reflexivity
import Test262TypedFromTruncate

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFromTruncate.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source (last : String) :=
  "let values=[11,{valueOf(){values.length=0;return 29;}},37];let ta=Int32Array.from(values);" ++
  "assert.sameValue(ta.length,3);assert.sameValue(ta[0],11);" ++
  "assert.sameValue(ta[1],29);assert.sameValue(ta[2]," ++ last ++ ");"

example : accepts (source "37") = true := by kernel_rfl
example : accepts (source "0") = false := by kernel_rfl

def line (sep : String) : Bool :=
  match lexAll ("{valueOf(){values.length=0;return" ++ sep ++ "29;}}") with
  | .error _ => false
  | .ok ts => (Read.method ts).isSome

example : line " " = true := by kernel_rfl
example : line "\n" = false := by kernel_rfl

example : removed (initial ⟨11,0,29,37,3,11,29,37⟩) = false := by kernel_rfl
example : test ⟨11,0,29,37,3,11,29,0⟩ true = false := by kernel_rfl

#print axioms JsProof.Test262.TypedFromTruncate.passBoth
#print axioms JsProof.Test262.TypedFromTruncate.retained
#print axioms JsProof.Test262.TypedFromTruncate.assigned
#print axioms JsProof.Test262.TypedFromTruncate.fresh_view
#print axioms JsProof.Test262.TypedFromTruncate.written
end JsProof.Test262.TypedFromTruncate.Checks
