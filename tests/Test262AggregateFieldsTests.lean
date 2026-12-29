import Test262AggregateFields
import Test262AggregateFieldsNumber
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AggregateFields.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "var case1=new AggregateError([],undefined);assert.sameValue(Object.prototype.hasOwnProperty.call(case1,\"message\"),false,\"sample\");var case2=new AggregateError([]);assert.sameValue(Object.prototype.hasOwnProperty.call(case2,\"message\"),false,\"sample\");" = some true := by kernel_rfl
example : inspect true "var obj=new AggregateError([],{toString(){return 'ok';}});verifyProperty(obj,\"message\",{value:\"ok\",writable:true,enumerable:false,configurable:true,});" = some true := by kernel_rfl
example : inspect false "assert.sameValue(AggregateError.prototype.hasOwnProperty('errors'),false);" = some true := by kernel_rfl
example : inspect true "verifyProperty(AggregateError.prototype,\"name\",{value:\"AggregateError\",enumerable:false,writable:true,configurable:true});" = some true := by kernel_rfl
example : inspect true "var case1=new AggregateError([],false);verifyProperty(case1,\"message\",{value:\"false\",writable:true,enumerable:false,configurable:true,});var case2=new AggregateError([],null);verifyProperty(case2,\"message\",{value:\"null\",writable:true,enumerable:false,configurable:true,});var case3=new AggregateError([],\"false\");verifyProperty(case3,\"message\",{value:\"false\",writable:true,enumerable:false,configurable:true,});var case4=new AggregateError([],42);verifyProperty(case4,\"message\",{value:\"42\",writable:true,enumerable:false,configurable:true,});var case5=new AggregateError([],true);verifyProperty(case5,\"message\",{value:\"true\",writable:true,enumerable:false,configurable:true,});" = some true := by kernel_rfl
example : inspect true "var obj=new AggregateError([],42);verifyProperty(obj,\"message\",{value:\"43\",writable:true,enumerable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect true "var obj=new AggregateError([],null);verifyProperty(obj,\"message\",{value:\"undefined\",writable:true,enumerable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect true "var obj=new AggregateError([],{toString(){return\n'ok';}});verifyProperty(obj,\"message\",{value:\"ok\",writable:true,enumerable:false,configurable:true,});" = none := by kernel_rfl
example : inspect true "var obj=new AggregateError([],{valueOf(){return 'ok';}});verifyProperty(obj,\"message\",{value:\"ok\",writable:true,enumerable:false,configurable:true,});" = none := by kernel_rfl
example : inspect true "var obj=new AggregateError([],{toString(){return 'ok';}});verifyProperty(obj,\"message\",{value:\"ok\",writable:false,enumerable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect true "var obj=new AggregateError([],{toString(){return 'ok';}});verifyProperty(obj,\"message\",{value:\"ok\",writable:true,enumerable:false,configurable:false,});" = some false := by kernel_rfl
example : inspect true "var obj=new AggregateError([],41);verifyProperty(obj,\"message\",{value:\"41\",writable:true,enumerable:false,configurable:true,});" = none := by kernel_rfl
example : inspect true "verifyProperty(AggregateError.prototype,\"name\",{value:\"AggregateError\",enumerable:true,writable:true,configurable:true});" = some false := by kernel_rfl
example : inspect false "verifyProperty(AggregateError.prototype,\"name\",{value:\"AggregateError\",enumerable:false,writable:true,configurable:true});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(AggregateError.prototype.hasOwnProperty('errors'),false);" = some false := by kernel_rfl
example : inspect false "var case1=new AggregateError([],null);assert.sameValue(Object.prototype.hasOwnProperty.call(case1,\"message\"),false,\"sample\");var case2=new AggregateError([]);assert.sameValue(Object.prototype.hasOwnProperty.call(case2,\"message\"),false,\"sample\");" = none := by kernel_rfl
example : inspect false "var case1=new AggregateError([],undefined);assert.sameValue(Object.prototype.hasOwnProperty.call(case1,\"message\"),false,\"sample\");var case1=new AggregateError([]);assert.sameValue(Object.prototype.hasOwnProperty.call(case2,\"message\"),false,\"sample\");" = none := by kernel_rfl
example : inspect false "assert.sameValue(AggregateError.prototype.hasOwnProperty('errors'),false);bad()" = none := by kernel_rfl
example : inspect true "var case1=new AggregateError([],false);verifyProperty(case1,\"message\",{value:\"false\",writable:true,enumerable:false,configurable:true,});var case2=new AggregateError([],null);verifyProperty(case2,\"message\",{value:\"null\",writable:true,enumerable:false,configurable:true,});var case99=new AggregateError([],\"false\");verifyProperty(case3,\"message\",{value:\"false\",writable:true,enumerable:false,configurable:true,});var case4=new AggregateError([],42);verifyProperty(case4,\"message\",{value:\"42\",writable:true,enumerable:false,configurable:true,});var case5=new AggregateError([],true);verifyProperty(case5,\"message\",{value:\"true\",writable:true,enumerable:false,configurable:true,});" = none := by kernel_rfl
example : inspect true "verifyProperty(AggregateError.prototype,\"name\",{value:\"Error\",enumerable:false,writable:true,configurable:true});" = some false := by kernel_rfl

end JsProof.Test262.AggregateFields.Tests

#print axioms JsProof.Test262.AggregateFields.V
#print axioms JsProof.Test262.AggregateFields.Store
#print axioms JsProof.Test262.AggregateFields.p
#print axioms JsProof.Test262.AggregateFields.ctor
#print axioms JsProof.Test262.AggregateFields.empty
#print axioms JsProof.Test262.AggregateFields.blank
#print axioms JsProof.Test262.AggregateFields.Message
#print axioms JsProof.Test262.AggregateFields.Message.render
#print axioms JsProof.Test262.AggregateFields.Message.good
#print axioms JsProof.Test262.AggregateFields.Message.raw
#print axioms JsProof.Test262.AggregateFields.number
#print axioms JsProof.Test262.AggregateFields.ops
#print axioms JsProof.Test262.AggregateFields.object
#print axioms JsProof.Test262.AggregateFields.Input
#print axioms JsProof.Test262.AggregateFields.method
#print axioms JsProof.Test262.AggregateFields.extracted
#print axioms JsProof.Test262.AggregateFields.convert
#print axioms JsProof.Test262.AggregateFields.argArray
#print axioms JsProof.Test262.AggregateFields.addMethod
#print axioms JsProof.Test262.AggregateFields.fnId
#print axioms JsProof.Test262.AggregateFields.receiver
#print axioms JsProof.Test262.AggregateFields.prepare
#print axioms JsProof.Test262.AggregateFields.prepared
#print axioms JsProof.Test262.AggregateFields.value
#print axioms JsProof.Test262.AggregateFields.callback
#print axioms JsProof.Test262.AggregateFields.first
#print axioms JsProof.Test262.AggregateFields.id
#print axioms JsProof.Test262.AggregateFields.beforeCopy
#print axioms JsProof.Test262.AggregateFields.init_message
#print axioms JsProof.Test262.AggregateFields.Begun
#print axioms JsProof.Test262.AggregateFields.begin
#print axioms JsProof.Test262.AggregateFields.allocatedErrors
#print axioms JsProof.Test262.AggregateFields.resultObject
#print axioms JsProof.Test262.AggregateFields.result
#print axioms JsProof.Test262.AggregateFields.Copied
#print axioms JsProof.Test262.AggregateFields.copy
#print axioms JsProof.Test262.AggregateFields.Expected
#print axioms JsProof.Test262.AggregateFields.Test
#print axioms JsProof.Test262.AggregateFields.equalField
#print axioms JsProof.Test262.AggregateFields.Test.approved
#print axioms JsProof.Test262.AggregateFields.Test.observed
#print axioms JsProof.Test262.AggregateFields.Ran
#print axioms JsProof.Test262.AggregateFields.build
#print axioms JsProof.Test262.AggregateFields.checked
#print axioms JsProof.Test262.AggregateFields.Ran.ext
#print axioms JsProof.Test262.AggregateFields.Sequence
#print axioms JsProof.Test262.AggregateFields.Sequence.ext
#print axioms JsProof.Test262.AggregateFields.accepted_iff
#print axioms JsProof.Test262.AggregateFields.full
#print axioms JsProof.Test262.AggregateFields.realm
#print axioms JsProof.Test262.AggregateFields.reads
#print axioms JsProof.Test262.AggregateFields.attached
#print axioms JsProof.Test262.AggregateFields.no_errors
#print axioms JsProof.Test262.AggregateFields.Field
#print axioms JsProof.Test262.AggregateFields.Field.key
#print axioms JsProof.Test262.AggregateFields.Field.actual
#print axioms JsProof.Test262.AggregateFields.builtin
#print axioms JsProof.Test262.AggregateFields.inspect
#print axioms JsProof.Test262.AggregateFields.inspect_iff
#print axioms JsProof.Test262.AggregateFields.Program
#print axioms JsProof.Test262.AggregateFields.Program.helper
#print axioms JsProof.Test262.AggregateFields.approved
#print axioms JsProof.Test262.AggregateFields.Observed
#print axioms JsProof.Test262.AggregateFields.approved_iff
#print axioms JsProof.Test262.AggregateFields.lex
#print axioms JsProof.Test262.AggregateFields.flag
#print axioms JsProof.Test262.AggregateFields.expectation
#print axioms JsProof.Test262.AggregateFields.prototype
#print axioms JsProof.Test262.AggregateFields.field
#print axioms JsProof.Test262.AggregateFields.beginCase
#print axioms JsProof.Test262.AggregateFields.argument
#print axioms JsProof.Test262.AggregateFields.checks
#print axioms JsProof.Test262.AggregateFields.same
#print axioms JsProof.Test262.AggregateFields.absent
#print axioms JsProof.Test262.AggregateFields.parse
#print axioms JsProof.Test262.AggregateFields.Pass
#print axioms JsProof.Test262.AggregateFields.verified
#print axioms JsProof.Test262.AggregateFields.Pass.replay
#print axioms JsProof.Test262.AggregateFields.numeric
#print axioms JsProof.Test262.AggregateFields.codec_number
