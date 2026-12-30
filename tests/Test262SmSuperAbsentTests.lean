import Test262SmSuperAbsent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperAbsent.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "var o={access(){super.absent.other}};assert.throws(TypeError,o.access);" = some true := by kernel_rfl
example : inspect false "var o={access(){super.absent.other}};assert.throws(TypeError,o.access);" = some true := by kernel_rfl
example : inspect true "class A{constructor(){super['absent']()}}assert.throws(TypeError,()=>new A());var ol={A(){super.foo()}};assert.throws(TypeError,()=>ol.A());var olElem={A(){var prop='actual';super[prop]()}};assert.throws(TypeError,()=>olElem.A())" = some true := by kernel_rfl
example : inspect false "f();function f(){var tokenCodes={get try(){try{super.foo()}catch(e){}}};var arr=['try',];for(var i=0;i<arr.length;i++){if(tokenCodes[arr[i]]!==i){};}}" = some true := by kernel_rfl
example : inspect true "f();function f(){var tokenCodes={get try(){try{super.foo()}catch(e){}}};var arr=['other',];for(var i=0;i<arr.length;i++){if(tokenCodes[arr[i]]!==i){};}}" = some false := by kernel_rfl
example : inspect false "var o={access(){super.constructor.other}};assert.throws(TypeError,o.access);" = none := by kernel_rfl
example : inspect false "class A{constructor(){super['absent']()}}assert.throws(TypeError,()=>new A());var ol={A(){super.foo()}};assert.throws(TypeError,()=>ol.A());var olElem={A(){var prop='toString';super[prop]()}};assert.throws(TypeError,()=>olElem.A())" = none := by kernel_rfl
example : inspect true "class A{constructor(){super['absent']()}}assert.throws(TypeError,()=>new A());var ol={A(){super.foo()}};assert.throws(TypeError,()=>ol.A());var olElem={A(){var prop='actual';super[prop]()}};assert.throws(TypeError,()=>ol.A())" = none := by kernel_rfl
example : inspect false "f();function f(){var tokenCodes={get try(){try{super.foo()}catch(e){}}};var arr=['try',];for(var i=0;i<arr.length;i++){if(tokenCodes[arr[i]]! ==i){};}}" = none := by kernel_rfl
example : inspect false "f();function f(){var tokenCodes={get try(){try{super.foo()}catch(e){}}};var arr=['try',];for(var i=0;i<arr.length;i\n++){if(tokenCodes[arr[i]]!==i){};}}" = none := by kernel_rfl
example : inspect false "var o={access(){super.absent.other}};assert.throws(TypeError,o.access);;hidden()" = none := by kernel_rfl

end JsProof.Test262.SmSuperAbsent.Tests

#print axioms JsProof.Test262.SmSuperAbsent.unequal
#print axioms JsProof.Test262.SmSuperAbsent.piece
#print axioms JsProof.Test262.SmSuperAbsent.scheme
#print axioms JsProof.Test262.SmSuperAbsent.lex
#print axioms JsProof.Test262.SmSuperAbsent.Missing
#print axioms JsProof.Test262.SmSuperAbsent.Missing.name
#print axioms JsProof.Test262.SmSuperAbsent.candidate
#print axioms JsProof.Test262.SmSuperAbsent.literal
#print axioms JsProof.Test262.SmSuperAbsent.identifier
#print axioms JsProof.Test262.SmSuperAbsent.Program
#print axioms JsProof.Test262.SmSuperAbsent.endMethod
#print axioms JsProof.Test262.SmSuperAbsent.callback
#print axioms JsProof.Test262.SmSuperAbsent.endCall
#print axioms JsProof.Test262.SmSuperAbsent.chain
#print axioms JsProof.Test262.SmSuperAbsent.header
#print axioms JsProof.Test262.SmSuperAbsent.close
#print axioms JsProof.Test262.SmSuperAbsent.calls
#print axioms JsProof.Test262.SmSuperAbsent.getter
#print axioms JsProof.Test262.SmSuperAbsent.parse
#print axioms JsProof.Test262.SmSuperAbsent.reference
#print axioms JsProof.Test262.SmSuperAbsent.location
#print axioms JsProof.Test262.SmSuperAbsent.invoke
#print axioms JsProof.Test262.SmSuperAbsent.Lookup
#print axioms JsProof.Test262.SmSuperAbsent.missing
#print axioms JsProof.Test262.SmSuperAbsent.ops
#print axioms JsProof.Test262.SmSuperAbsent.call
#print axioms JsProof.Test262.SmSuperAbsent.follow
#print axioms JsProof.Test262.SmSuperAbsent.Lookup.chain
#print axioms JsProof.Test262.SmSuperAbsent.proto
#print axioms JsProof.Test262.SmSuperAbsent.typeCtor
#print axioms JsProof.Test262.SmSuperAbsent.start
#print axioms JsProof.Test262.SmSuperAbsent.issue
#print axioms JsProof.Test262.SmSuperAbsent.after
#print axioms JsProof.Test262.SmSuperAbsent.signal
#print axioms JsProof.Test262.SmSuperAbsent.ignore
#print axioms JsProof.Test262.SmSuperAbsent.catches
#print axioms JsProof.Test262.SmSuperAbsent.Caught
#print axioms JsProof.Test262.SmSuperAbsent.caught
#print axioms JsProof.Test262.SmSuperAbsent.methodObject
#print axioms JsProof.Test262.SmSuperAbsent.chainHeap
#print axioms JsProof.Test262.SmSuperAbsent.Chain
#print axioms JsProof.Test262.SmSuperAbsent.chain_ok
#print axioms JsProof.Test262.SmSuperAbsent.cl
#print axioms JsProof.Test262.SmSuperAbsent.constructed
#print axioms JsProof.Test262.SmSuperAbsent.left
#print axioms JsProof.Test262.SmSuperAbsent.right
#print axioms JsProof.Test262.SmSuperAbsent.localVar
#print axioms JsProof.Test262.SmSuperAbsent.environment
#print axioms JsProof.Test262.SmSuperAbsent.constructor
#print axioms JsProof.Test262.SmSuperAbsent.MissingCalls
#print axioms JsProof.Test262.SmSuperAbsent.calls_ok
#print axioms JsProof.Test262.SmSuperAbsent.Getter.function
#print axioms JsProof.Test262.SmSuperAbsent.Getter.prepared
#print axioms JsProof.Test262.SmSuperAbsent.Getter.accessor
#print axioms JsProof.Test262.SmSuperAbsent.Getter.tokens
#print axioms JsProof.Test262.SmSuperAbsent.Getter.entry
#print axioms JsProof.Test262.SmSuperAbsent.Getter.arr
#print axioms JsProof.Test262.SmSuperAbsent.Getter.ready
#print axioms JsProof.Test262.SmSuperAbsent.Getter.issueOnCall
#print axioms JsProof.Test262.SmSuperAbsent.Getter.calls
#print axioms JsProof.Test262.SmSuperAbsent.Getter.Body
#print axioms JsProof.Test262.SmSuperAbsent.Getter.Trace
#print axioms JsProof.Test262.SmSuperAbsent.Getter.traces
#print axioms JsProof.Test262.SmSuperAbsent.approved
#print axioms JsProof.Test262.SmSuperAbsent.Runs
#print axioms JsProof.Test262.SmSuperAbsent.approved_iff
#print axioms JsProof.Test262.SmSuperAbsent.Pass
#print axioms JsProof.Test262.SmSuperAbsent.verified
#print axioms JsProof.Test262.SmSuperAbsent.both
#print axioms JsProof.Test262.SmSuperAbsent.Pass.replay
