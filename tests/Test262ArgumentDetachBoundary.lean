import Test262ArgumentDetach
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Detach

private def checked (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check .both true p

theorem two_empty : checked r#";;(function(first, second) {
  delete arguments[0];
  Object.defineProperty(arguments, "0", { value: 22, writable: true, enumerable: true, configurable: true });
  if (first !== 7) { throw new Test262Error("first changed to " + first); }
  verifyProperty(arguments, "0", { value: 22, writable: true, enumerable: true, configurable: true, });
}(7, 6));"# = none := by kernel_rfl

theorem split_inequality : checked r#";(function(first, second) {
  delete arguments[0];
  Object.defineProperty(arguments, "0", { value: 22, writable: true, enumerable: true, configurable: true });
  if (first ! == 7) { throw new Test262Error("first changed to " + first); }
  verifyProperty(arguments, "0", { value: 22, writable: true, enumerable: true, configurable: true, });
}(7, 6));"# = none := by kernel_rfl

end JsProof.Test262.ArgumentScripts.Detach

#print axioms JsProof.Test262.ArgumentScripts.Detach.two_empty
#print axioms JsProof.Test262.ArgumentScripts.Detach.split_inequality
