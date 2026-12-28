import Test262TryBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryBindings.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def exampleSource (expr arg want : String) :=
  "function f(o){var x=1;function innerf(o,x){var x=3;try{throw o;}catch(e){return " ++
    expr ++ ";}}return innerf(o," ++ arg ++ ");}assert.sameValue(f({x:4})," ++ want ++ ");"

theorem lexical : accepted (exampleSource "x" "2" "3") = true := by kernel_rfl
theorem property : accepted (exampleSource "e.x" "2" "4") = true := by kernel_rfl

theorem shadowed : accepted (exampleSource "x" "2" "2") = false := by kernel_rfl
theorem wrongReference : accepted (exampleSource "e.x" "2" "3") = false := by kernel_rfl
theorem extraArg : accepted (exampleSource "x" "2,7" "3") = false := by kernel_rfl
theorem returnLine : accepted (exampleSource "/*\n*/x" "2" "3") = false := by kernel_rfl
theorem suffix : accepted (exampleSource "x" "2" "3" ++ "f({});") = false := by kernel_rfl


end JsProof.Test262.TryBindings.Tests

#print axioms JsProof.Test262.TryBindings.Origin
#print axioms JsProof.Test262.TryBindings.Program
#print axioms JsProof.Test262.TryBindings.World
#print axioms JsProof.Test262.TryBindings.key
#print axioms JsProof.Test262.TryBindings.literal
#print axioms JsProof.Test262.TryBindings.setup
#print axioms JsProof.Test262.TryBindings.Program.heap
#print axioms JsProof.Test262.TryBindings.noGetter
#print axioms JsProof.Test262.TryBindings.useX
#print axioms JsProof.Test262.TryBindings.access
#print axioms JsProof.Test262.TryBindings.handler
#print axioms JsProof.Test262.TryBindings.innerCall
#print axioms JsProof.Test262.TryBindings.Called
#print axioms JsProof.Test262.TryBindings.called_iff
#print axioms JsProof.Test262.TryBindings.returned_iff
#print axioms JsProof.Test262.TryBindings.binding_iff
#print axioms JsProof.Test262.TryBindings.property_iff
#print axioms JsProof.Test262.TryBindings.inner_wins
#print axioms JsProof.Test262.TryBindings.parameter_wins
#print axioms JsProof.Test262.TryBindings.inherited
#print axioms JsProof.Test262.TryBindings.field_read
#print axioms JsProof.Test262.TryBindings.absent
#print axioms JsProof.Test262.TryBindings.unchanged
#print axioms JsProof.Test262.TryBindings.lex
#print axioms JsProof.Test262.TryBindings.Reader
#print axioms JsProof.Test262.TryBindings.value
#print axioms JsProof.Test262.TryBindings.declaration
#print axioms JsProof.Test262.TryBindings.returns
#print axioms JsProof.Test262.TryBindings.supplied
#print axioms JsProof.Test262.TryBindings.payload
#print axioms JsProof.Test262.TryBindings.parse
#print axioms JsProof.Test262.TryBindings.check
#print axioms JsProof.Test262.TryBindings.Observed
#print axioms JsProof.Test262.TryBindings.check_iff
#print axioms JsProof.Test262.TryBindings.Pass
#print axioms JsProof.Test262.TryBindings.pass_both
#print axioms JsProof.Test262.TryBindings.replay
#print axioms JsProof.Test262.TryBindings.Tests.lexical
#print axioms JsProof.Test262.TryBindings.Tests.property
#print axioms JsProof.Test262.TryBindings.Tests.shadowed
#print axioms JsProof.Test262.TryBindings.Tests.wrongReference
#print axioms JsProof.Test262.TryBindings.Tests.extraArg
#print axioms JsProof.Test262.TryBindings.Tests.returnLine
#print axioms JsProof.Test262.TryBindings.Tests.suffix
