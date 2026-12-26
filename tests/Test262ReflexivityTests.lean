import Test262Reflexivity
import Test262Source

set_option Elab.async false
namespace JsProof.Test262

theorem comment_example : headerOK "/* valid */" = true := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'JsProof.Test262._example._proof_1' has type
  true = true
but it is expected to have type
  headerOK "/* open" = true
-/
#guard_msgs in
example : headerOK "/* open" = true := by kernel_rfl

/-- error: expected closed equality -/
#guard_msgs in
example (s : String) : headerOK s = true := by kernel_rfl

/-- error: expected equality -/
#guard_msgs in
example : False := by kernel_rfl

end JsProof.Test262
#print axioms JsProof.Test262.comment_example
