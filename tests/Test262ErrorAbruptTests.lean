import Test262ErrorAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorAbrupt.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "['name','message'].forEach(function(key){Object.defineProperty(this,key,{ get:function(){throw new Test262Error(key+' lookup should not be performed');}, });},this);var toString=Error.prototype.toString; assert.throws(TypeError,function(){toString();});" = some true := by kernel_rfl
example : inspect "[undefined,null, 1,true,\"string\", Symbol()].forEach((v)=>{assert.throws(TypeError,()=>{Error.prototype.toString.call(v);},`Error.prototype.toString.call(${String(v)})`);});" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){Error.prototype.toString.call({get message(){ throw new Test262Error; }});},'failed');assert.throws(Test262Error,function(){Error.prototype.toString.call({get name(){ throw new Test262Error; }});},'failed');" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){EvalError(Symbol());},'failed');assert.throws(TypeError,function(){URIError({toString:undefined,valueOf:undefined})},'failed');" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Error.prototype.toString.call({message:{valueOf:undefined,toString:undefined}});},'failed');" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Error.prototype.toString.call({message: Symbol()});},'failed');" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){Error.prototype.toString.call({get name(){ throw new Test262Error; }});},'failed')\r\nassert.throws(TypeError,function(){EvalError(Symbol());},'failed');" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){EvalError(Symbol());},'failed');" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Error.prototype.toString.call({get name(){ throw new Test262Error; }});},'failed');" = some false := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){Error.prototype.toString.call({get message(){ throw\nnew Test262Error; }});},'failed');" = none := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){Error.prototype.toString.call({get message(){ throw new Test262Error; }});},'failed')assert.throws(TypeError,function(){EvalError(Symbol());},'failed');" = none := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){Error.prototype.toString.call({get constructor(){ throw new Test262Error; }});},'failed');" = none := by kernel_rfl
example : inspect "['name','message'].forEach(function(key){Object.defineProperty(this,key,{ get:function(){throw new Test262Error(key+' lookup should not be performed');}, });},this);var toString=Error.prototype.toString; assert.throws(TypeError,function(){toString.call(this);});" = none := by kernel_rfl
example : inspect "['name','message'].forEach(function(key){Object.defineProperty(this,key,{ get:function(){throw\nnew Test262Error(key+' lookup should not be performed');}, });},this);var toString=Error.prototype.toString; assert.throws(TypeError,function(){toString();});" = none := by kernel_rfl
example : inspect "['name','message'].forEach(function(key){Object.defineProperty(this,key,{ get:function(){throw new Test262Error(key+' lookup should not be performed');}, });});var toString=Error.prototype.toString; assert.throws(TypeError,function(){toString();});" = none := by kernel_rfl
example : inspect "[undefined,null, 1,true,\"string\", {}].forEach((v)=>{assert.throws(TypeError,()=>{Error.prototype.toString.call(v);},`Error.prototype.toString.call(${String(v)})`);});" = none := by kernel_rfl
example : inspect "[undefined,null, 1,true,\"string\", Symbol()].forEach((v)\n=>{assert.throws(TypeError,()=>{Error.prototype.toString.call(v);},`Error.prototype.toString.call(${String(v)})`);});" = none := by kernel_rfl
example : inspect "[undefined,null, 1,true,\"string\", Symbol()].forEach((v)=>{assert.throws(TypeError,()=>{Error.prototype.toString.call(v);},`Error.prototype.toString.call(${v})`);});" = none := by kernel_rfl
example : inspect "[undefined,null, 1,true,\"string\", Symbol()].forEach((v)=>{assert.throws(TypeError,()=>{Error.prototype.toString.call(this);},`Error.prototype.toString.call(${String(v)})`);});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Error({toString:undefined,toString:undefined})},'failed');" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){new Error(Symbol());},'failed');" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){RangeError(Symbol(),{});},'failed');" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){EvalError(Symbol());},'failed');missing" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.ErrorAbrupt.Tests

#print axioms JsProof.Test262.ErrorAbrupt.V
#print axioms JsProof.Test262.ErrorAbrupt.Store
#print axioms JsProof.Test262.ErrorAbrupt.initMessage
#print axioms JsProof.Test262.ErrorAbrupt.absent
#print axioms JsProof.Test262.ErrorAbrupt.rejected
#print axioms JsProof.Test262.ErrorAbrupt.before_cause
#print axioms JsProof.Test262.ErrorAbrupt.installed
#print axioms JsProof.Test262.ErrorAbrupt.blocked
#print axioms JsProof.Test262.ErrorAbrupt.rejectedText
#print axioms JsProof.Test262.ErrorAbrupt.symbol_rejected
#print axioms JsProof.Test262.ErrorAbrupt.missing_both
#print axioms JsProof.Test262.ErrorAbrupt.Realm
#print axioms JsProof.Test262.ErrorAbrupt.start
#print axioms JsProof.Test262.ErrorAbrupt.Realm.alloc
#print axioms JsProof.Test262.ErrorAbrupt.Bad
#print axioms JsProof.Test262.ErrorAbrupt.Bad.argument
#print axioms JsProof.Test262.ErrorAbrupt.quiet
#print axioms JsProof.Test262.ErrorAbrupt.Bad.reject
#print axioms JsProof.Test262.ErrorAbrupt.Realm.resolve
#print axioms JsProof.Test262.ErrorAbrupt.constructor
#print axioms JsProof.Test262.ErrorAbrupt.generic
#print axioms JsProof.Test262.ErrorAbrupt.render
#print axioms JsProof.Test262.ErrorAbrupt.Site
#print axioms JsProof.Test262.ErrorAbrupt.Site.receiver
#print axioms JsProof.Test262.ErrorAbrupt.Site.run
#print axioms JsProof.Test262.ErrorAbrupt.failAt
#print axioms JsProof.Test262.ErrorAbrupt.testCtor
#print axioms JsProof.Test262.ErrorAbrupt.testProto
#print axioms JsProof.Test262.ErrorAbrupt.testPrototype
#print axioms JsProof.Test262.ErrorAbrupt.initial
#print axioms JsProof.Test262.ErrorAbrupt.Prepared
#print axioms JsProof.Test262.ErrorAbrupt.boot
#print axioms JsProof.Test262.ErrorAbrupt.Prepared.more
#print axioms JsProof.Test262.ErrorAbrupt.testError
#print axioms JsProof.Test262.ErrorAbrupt.getter
#print axioms JsProof.Test262.ErrorAbrupt.entered
#print axioms JsProof.Test262.ErrorAbrupt.brand
#print axioms JsProof.Test262.ErrorAbrupt.abruptLookup
#print axioms JsProof.Test262.ErrorAbrupt.stops_at_name
#print axioms JsProof.Test262.ErrorAbrupt.Field
#print axioms JsProof.Test262.ErrorAbrupt.Field.key
#print axioms JsProof.Test262.ErrorAbrupt.Field.ownObject
#print axioms JsProof.Test262.ErrorAbrupt.Field.receiver
#print axioms JsProof.Test262.ErrorAbrupt.Field.show
#print axioms JsProof.Test262.ErrorAbrupt.Field.throws
#print axioms JsProof.Test262.ErrorAbrupt.Request
#print axioms JsProof.Test262.ErrorAbrupt.Request.run
#print axioms JsProof.Test262.ErrorAbrupt.Request.leaves
#print axioms JsProof.Test262.ErrorAbrupt.Request.harness
#print axioms JsProof.Test262.ErrorAbrupt.Caught
#print axioms JsProof.Test262.ErrorAbrupt.Request.caught
#print axioms JsProof.Test262.ErrorAbrupt.Caught.unique
#print axioms JsProof.Test262.ErrorAbrupt.Check
#print axioms JsProof.Test262.ErrorAbrupt.agrees
#print axioms JsProof.Test262.ErrorAbrupt.Sequence
#print axioms JsProof.Test262.ErrorAbrupt.sequence_iff
#print axioms JsProof.Test262.ErrorAbrupt.declared
#print axioms JsProof.Test262.ErrorAbrupt.insert
#print axioms JsProof.Test262.ErrorAbrupt.first
#print axioms JsProof.Test262.ErrorAbrupt.poisoned
#print axioms JsProof.Test262.ErrorAbrupt.setup
#print axioms JsProof.Test262.ErrorAbrupt.globals
#print axioms JsProof.Test262.ErrorAbrupt.traps
#print axioms JsProof.Test262.ErrorAbrupt.Bare
#print axioms JsProof.Test262.ErrorAbrupt.unbound
#print axioms JsProof.Test262.ErrorAbrupt.global_would_throw
#print axioms JsProof.Test262.ErrorAbrupt.Primitive
#print axioms JsProof.Test262.ErrorAbrupt.Primitive.value
#print axioms JsProof.Test262.ErrorAbrupt.Primitive.shown
#print axioms JsProof.Test262.ErrorAbrupt.diagnosticOps
#print axioms JsProof.Test262.ErrorAbrupt.Primitive.message
#print axioms JsProof.Test262.ErrorAbrupt.Primitive.Refused
#print axioms JsProof.Test262.ErrorAbrupt.primitive
#print axioms JsProof.Test262.ErrorAbrupt.receivers
#print axioms JsProof.Test262.ErrorAbrupt.each
#print axioms JsProof.Test262.ErrorAbrupt.diagnose
#print axioms JsProof.Test262.ErrorAbrupt.scan
#print axioms JsProof.Test262.ErrorAbrupt.lex
#print axioms JsProof.Test262.ErrorAbrupt.Program
#print axioms JsProof.Test262.ErrorAbrupt.stringify
#print axioms JsProof.Test262.ErrorAbrupt.call
#print axioms JsProof.Test262.ErrorAbrupt.overKeys
#print axioms JsProof.Test262.ErrorAbrupt.throws
#print axioms JsProof.Test262.ErrorAbrupt.bare
#print axioms JsProof.Test262.ErrorAbrupt.eachValue
#print axioms JsProof.Test262.ErrorAbrupt.argument
#print axioms JsProof.Test262.ErrorAbrupt.operation
#print axioms JsProof.Test262.ErrorAbrupt.statementEnd
#print axioms JsProof.Test262.ErrorAbrupt.check
#print axioms JsProof.Test262.ErrorAbrupt.many
#print axioms JsProof.Test262.ErrorAbrupt.parse
#print axioms JsProof.Test262.ErrorAbrupt.approved
#print axioms JsProof.Test262.ErrorAbrupt.Observed
#print axioms JsProof.Test262.ErrorAbrupt.approved_iff
#print axioms JsProof.Test262.ErrorAbrupt.Pass
#print axioms JsProof.Test262.ErrorAbrupt.verified
#print axioms JsProof.Test262.ErrorAbrupt.Pass.replay
#print axioms JsProof.Test262.ErrorAbrupt.Pass.effects
