import Test262AsyncIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.AsyncIntrinsic.Examples

private def accepted (s : String) : Bool :=
  match AsyncConstruct.lexAll s with
  | .ok ts => (read name ts).isSome
  | .error _ => false

private def trial (key binding : String) : String :=
  "var AsyncGeneratorFunction=getWellKnownIntrinsicObject('%" ++ key ++
  "%');assert.sameValue(isConstructor(AsyncGeneratorFunction),true);new " ++ binding ++ "();"

theorem right_constructor : accepted (trial name name) = true := by kernel_rfl
theorem wrong_intrinsic : accepted (trial "AsyncFunction" name) = false := by kernel_rfl
theorem wrong_binding : accepted (trial name "AsyncFunction") = false := by kernel_rfl
theorem trailing_call : accepted (trial name name ++ "f();") = false := by kernel_rfl

end JsProof.Test262.AsyncIntrinsic.Examples

#print axioms JsProof.Test262.AsyncIntrinsic.success
#print axioms JsProof.Test262.AsyncIntrinsic.pass
#print axioms JsProof.Test262.AsyncIntrinsic.Examples.right_constructor
#print axioms JsProof.Test262.AsyncIntrinsic.Examples.wrong_intrinsic
#print axioms JsProof.Test262.AsyncIntrinsic.Examples.wrong_binding
#print axioms JsProof.Test262.AsyncIntrinsic.Examples.trailing_call
