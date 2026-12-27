import Test262AsyncRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncRendering.Tests


def diagnosed (body : String) : Bool :=
  match lexAll body with
  | .ok ts => (parse ts).isSome
  | _ => false

theorem classPair : diagnosed
    "assertNativeFunction(new Proxy(class{},{}));assertNativeFunction(new Proxy(class{},{apply(){}}).apply);" =
    true := by kernel_rfl

theorem mismatch : diagnosed
    "assertNativeFunction(new Proxy(class{},{}));assertNativeFunction(new Proxy(function(){},{apply(){}}).apply);" =
    false := by kernel_rfl

theorem getTrap : diagnosed
    "assertNativeFunction(new Proxy(class{},{}));assertNativeFunction(new Proxy(class{},{get(){}}).apply);" =
    false := by kernel_rfl

theorem wrongReceiver : diagnosed
    "assertNativeFunction(new Proxy({},{}));assertNativeFunction(new Proxy({},{apply(){}}).apply);" =
    false := by kernel_rfl

theorem missingArgument : diagnosed
    "assertNativeFunction(new Proxy(()=>{},{}));" = false := by kernel_rfl

theorem injectedCall : diagnosed
    "assertNativeFunction(function(){}.bind({}));run();" = false := by kernel_rfl

theorem splitArrow : diagnosed
    "assertNativeFunction(new Proxy(()\n=>{},{}));assertNativeFunction(new Proxy(()=>{},{apply(){}}).apply);" =
    false := by kernel_rfl

theorem symbolGetter : accepts (units "function get [Symbol.species]() { [native code] }") =
    true := by kernel_rfl

theorem missingGetPrefix : accepts (units "function [Symbol.species]() { [native code] }") =
    true := by kernel_rfl

theorem getterWithDefault :
    accepts (units "function get [Symbol.species](a=\u0060)\u0060) { [native code] }") = false := by kernel_rfl

theorem implementationDependent :
    ¬ (∀ text, Permitted none text → accepts text = true) :=
  no_unconditional_pass .anonymous

end JsProof.Test262.AsyncRendering.Tests

#print axioms JsProof.Test262.AsyncRendering.units
#print axioms JsProof.Test262.AsyncRendering.Name
#print axioms JsProof.Test262.AsyncRendering.Name.print
#print axioms JsProof.Test262.AsyncRendering.Parameters
#print axioms JsProof.Test262.AsyncRendering.Parameters.print
#print axioms JsProof.Test262.AsyncRendering.Form
#print axioms JsProof.Test262.AsyncRendering.Form.print
#print axioms JsProof.Test262.AsyncRendering.Permitted
#print axioms JsProof.Test262.AsyncRendering.spaces
#print axioms JsProof.Test262.AsyncRendering.letter
#print axioms JsProof.Test262.AsyncRendering.eatWord
#print axioms JsProof.Test262.AsyncRendering.skipAccessor
#print axioms JsProof.Test262.AsyncRendering.stumble
#print axioms JsProof.Test262.AsyncRendering.property
#print axioms JsProof.Test262.AsyncRendering.recognize
#print axioms JsProof.Test262.AsyncRendering.accepts
#print axioms JsProof.Test262.AsyncRendering.quoted_rejected
#print axioms JsProof.Test262.AsyncRendering.template_rejected
#print axioms JsProof.Test262.AsyncRendering.Constraint
#print axioms JsProof.Test262.AsyncRendering.Constraint.preferred
#print axioms JsProof.Test262.AsyncRendering.Constraint.initial
#print axioms JsProof.Test262.AsyncRendering.empty_accepted
#print axioms JsProof.Test262.AsyncRendering.permitted
#print axioms JsProof.Test262.AsyncRendering.two_results
#print axioms JsProof.Test262.AsyncRendering.no_unconditional_pass
#print axioms JsProof.Test262.AsyncRendering.Target
#print axioms JsProof.Test262.AsyncRendering.Target.object
#print axioms JsProof.Test262.AsyncRendering.target_callable
#print axioms JsProof.Test262.AsyncRendering.Program
#print axioms JsProof.Test262.AsyncRendering.subjects
#print axioms JsProof.Test262.AsyncRendering.names
#print axioms JsProof.Test262.AsyncRendering.classification
#print axioms JsProof.Test262.AsyncRendering.Outcome
#print axioms JsProof.Test262.AsyncRendering.Outcome.next
#print axioms JsProof.Test262.AsyncRendering.run
#print axioms JsProof.Test262.AsyncRendering.Compatible
#print axioms JsProof.Test262.AsyncRendering.render
#print axioms JsProof.Test262.AsyncRendering.render_valid
#print axioms JsProof.Test262.AsyncRendering.render_done
#print axioms JsProof.Test262.AsyncRendering.render_fails
#print axioms JsProof.Test262.AsyncRendering.both
#print axioms JsProof.Test262.AsyncRendering.caught_second
#print axioms JsProof.Test262.AsyncRendering.Tokens
#print axioms JsProof.Test262.AsyncRendering.lexAll
#print axioms JsProof.Test262.AsyncRendering.beginAssertion
#print axioms JsProof.Test262.AsyncRendering.receiver
#print axioms JsProof.Test262.AsyncRendering.bound
#print axioms JsProof.Test262.AsyncRendering.start
#print axioms JsProof.Test262.AsyncRendering.star
#print axioms JsProof.Test262.AsyncRendering.functionTarget
#print axioms JsProof.Test262.AsyncRendering.methodTarget
#print axioms JsProof.Test262.AsyncRendering.target
#print axioms JsProof.Test262.AsyncRendering.proxyStart
#print axioms JsProof.Test262.AsyncRendering.proxy
#print axioms JsProof.Test262.AsyncRendering.symbols
#print axioms JsProof.Test262.AsyncRendering.parse
#print axioms JsProof.Test262.AsyncRendering.Diagnostic
#print axioms JsProof.Test262.AsyncRendering.diagnostic
#print axioms JsProof.Test262.AsyncRendering.Diagnostic.no_guarantee
#print axioms JsProof.Test262.AsyncRendering.Tests.classPair
#print axioms JsProof.Test262.AsyncRendering.Tests.mismatch
#print axioms JsProof.Test262.AsyncRendering.Tests.getTrap
#print axioms JsProof.Test262.AsyncRendering.Tests.wrongReceiver
#print axioms JsProof.Test262.AsyncRendering.Tests.missingArgument
#print axioms JsProof.Test262.AsyncRendering.Tests.injectedCall
#print axioms JsProof.Test262.AsyncRendering.Tests.splitArrow
#print axioms JsProof.Test262.AsyncRendering.Tests.symbolGetter
#print axioms JsProof.Test262.AsyncRendering.Tests.missingGetPrefix
#print axioms JsProof.Test262.AsyncRendering.Tests.getterWithDefault
#print axioms JsProof.Test262.AsyncRendering.Tests.implementationDependent
