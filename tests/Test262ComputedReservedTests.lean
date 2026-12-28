import Test262ComputedReserved
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedReserved.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem repeatedValue :
    test "class C { ['constructor'](){return 4;} constructor(){} ['constructor'](){return 9;} } assert(C!==C.prototype.constructor,'identity');assert.sameValue(new C().constructor(),9,'latest');" = true := by kernel_rfl

theorem denied :
    test "assert.throws(TypeError,function(){class C4 { static ['constructor'](){} static set ['prototype'](_){} }});" = true := by kernel_rfl

theorem notDenied :
    test "assert.throws(TypeError,function(){class C4 { static get ['constructor'](){} }});" = false := by kernel_rfl

theorem noEarlyError :
    test "class C { ['constructor'](){} get ['constructor'](){} set ['constructor'](x){} }" = true := by kernel_rfl

theorem strictResult :
    completion true .declaration = Values.Datum.text ((bytes "use strict").map Char.toNat) := by kernel_rfl

theorem unhandled :
    test "class C { static *['prototype'](){} }" = false := by kernel_rfl

theorem notPrototypeFailure :
    test "assert.throws(TypeError,function(){class C { get ['prototype'](){} }});" = false := by kernel_rfl

theorem notTwoConstructors :
    test "class C { constructor(){} constructor(){} ['constructor'](){} }" = false := by kernel_rfl

theorem uncomputedPrototype :
    test "assert.throws(TypeError,function(){class C { static prototype(){} }});" = false := by kernel_rfl

theorem equalityChanged :
    test "class C { ['constructor'](){return 9;} } assert(C===C.prototype.constructor,'wrong identity');assert.sameValue(new C().constructor(),9,'value');" = false := by kernel_rfl

theorem preserveLast :
    test "class C { ['constructor'](){return 9;} ['constructor'](){return 3;} } assert(C!==C.prototype.constructor,'identity');assert.sameValue(new C().constructor(),9,'stale');" = false := by kernel_rfl

theorem checkReturn :
    test "class C { ['constructor'](){return\n9;} } assert(C!==C.prototype.constructor,'identity');assert.sameValue(new C().constructor(),9,'value');" = false := by kernel_rfl


end JsProof.Test262.ComputedReserved.Tests

#print axioms JsProof.Test262.ComputedReserved.Token
#print axioms JsProof.Test262.ComputedReserved.Tokens
#print axioms JsProof.Test262.ComputedReserved.Tag
#print axioms JsProof.Test262.ComputedReserved.scan
#print axioms JsProof.Test262.ComputedReserved.lex
#print axioms JsProof.Test262.ComputedReserved.Name
#print axioms JsProof.Test262.ComputedReserved.Name.units
#print axioms JsProof.Test262.ComputedReserved.Name.key
#print axioms JsProof.Test262.ComputedReserved.Kind
#print axioms JsProof.Test262.ComputedReserved.Definition
#print axioms JsProof.Test262.ComputedReserved.Item
#print axioms JsProof.Test262.ComputedReserved.Test
#print axioms JsProof.Test262.ComputedReserved.Program
#print axioms JsProof.Test262.ComputedReserved.others
#print axioms JsProof.Test262.ComputedReserved.same_ordinary_order
#print axioms JsProof.Test262.ComputedReserved.Read.take
#print axioms JsProof.Test262.ComputedReserved.Read.name
#print axioms JsProof.Test262.ComputedReserved.Read.body
#print axioms JsProof.Test262.ComputedReserved.Read.definition
#print axioms JsProof.Test262.ComputedReserved.Read.members
#print axioms JsProof.Test262.ComputedReserved.Read.declaration
#print axioms JsProof.Test262.ComputedReserved.Read.message
#print axioms JsProof.Test262.ComputedReserved.Read.assertions
#print axioms JsProof.Test262.ComputedReserved.parse
#print axioms JsProof.Test262.ComputedReserved.Kind.fields
#print axioms JsProof.Test262.ComputedReserved.Kind.valid
#print axioms JsProof.Test262.ComputedReserved.Kind.configurable
#print axioms JsProof.Test262.ComputedReserved.blocked
#print axioms JsProof.Test262.ComputedReserved.replaces
#print axioms JsProof.Test262.ComputedReserved.start
#print axioms JsProof.Test262.ComputedReserved.Kind.allocate
#print axioms JsProof.Test262.ComputedReserved.Definition.target
#print axioms JsProof.Test262.ComputedReserved.Completion
#print axioms JsProof.Test262.ComputedReserved.run
#print axioms JsProof.Test262.ComputedReserved.Evaluation
#print axioms JsProof.Test262.ComputedReserved.Evaluation.replay
#print axioms JsProof.Test262.ComputedReserved.run_iff
#print axioms JsProof.Test262.ComputedReserved.Evaluation.failure
#print axioms JsProof.Test262.ComputedReserved.calls
#print axioms JsProof.Test262.ComputedReserved.accepted
#print axioms JsProof.Test262.ComputedReserved.completion
#print axioms JsProof.Test262.ComputedReserved.check
#print axioms JsProof.Test262.ComputedReserved.Effects
#print axioms JsProof.Test262.ComputedReserved.check_iff
#print axioms JsProof.Test262.ComputedReserved.finalExpression
#print axioms JsProof.Test262.ComputedReserved.prior
#print axioms JsProof.Test262.ComputedReserved.last_statement
#print axioms JsProof.Test262.ComputedReserved.Pass
#print axioms JsProof.Test262.ComputedReserved.pass_both
#print axioms JsProof.Test262.ComputedReserved.replay
#print axioms JsProof.Test262.ComputedReserved.Tests.repeatedValue
#print axioms JsProof.Test262.ComputedReserved.Tests.denied
#print axioms JsProof.Test262.ComputedReserved.Tests.notDenied
#print axioms JsProof.Test262.ComputedReserved.Tests.noEarlyError
#print axioms JsProof.Test262.ComputedReserved.Tests.strictResult
#print axioms JsProof.Test262.ComputedReserved.Tests.unhandled
#print axioms JsProof.Test262.ComputedReserved.Tests.notPrototypeFailure
#print axioms JsProof.Test262.ComputedReserved.Tests.notTwoConstructors
#print axioms JsProof.Test262.ComputedReserved.Tests.uncomputedPrototype
#print axioms JsProof.Test262.ComputedReserved.Tests.equalityChanged
#print axioms JsProof.Test262.ComputedReserved.Tests.preserveLast
#print axioms JsProof.Test262.ComputedReserved.Tests.checkReturn
