import Test262SmStrictPut
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictPut.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = some true := by kernel_rfl
example : inspect true "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = some false := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,12);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = some false := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=12,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = some false := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),true);assert.sameValue(key in target,false);}" = some false := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,true);}" = some false := by kernel_rfl
example : inspect false "let primitives=[17,false,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = some true := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = none := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value.key=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = none := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,target),false);assert.sameValue(key in target,false);}" = none := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}" = none := by kernel_rfl
example : inspect false "let primitives=[17,true,\"hello\",Symbol()];let key=\"key\";for(let value of primitives){assert.sameValue(value.x=11,11);assert.sameValue(value[key]=13,13);assert.throws(TypeError,function(){\"use strict\";value.x=15;});assert.throws(TypeError,function(){\"use strict\";value[key]=17;});let target={};assert.sameValue(Reflect.set(target,key,19,value),false);assert.sameValue(key in target,false);}z;" = none := by kernel_rfl
example : inspect false "function strict(){\"use strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = some true := by kernel_rfl
example : inspect true "function strict(){\"use strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = some true := by kernel_rfl
example : inspect true "function strict(){\"use strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(false);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = some false := by kernel_rfl
example : inspect false "function strict(){\"use strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(obj);});strict.call({});" = none := by kernel_rfl
example : inspect true "function strict(){\"use strict\";this.insert=function(){};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = none := by kernel_rfl
example : inspect true "function strict(){\"use strict\";this[insert]=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = none := by kernel_rfl
example : inspect false "function strict(){\"use strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call(undefined);" = none := by kernel_rfl
example : inspect false "function strict(){\"use\\x20strict\";this.insert=function(){bar();};function bar(){}}assert.throws(TypeError,function(){strict.call(null);});assert.throws(TypeError,function(){strict.call(undefined);});strict.call({});" = none := by kernel_rfl

end JsProof.Test262.SmStrictPut.Tests

#print axioms JsProof.Test262.SmStrictPut.lex
#print axioms JsProof.Test262.SmStrictPut.Elements
#print axioms JsProof.Test262.SmStrictPut.Elements.values
#print axioms JsProof.Test262.SmStrictPut.elements
#print axioms JsProof.Test262.SmStrictPut.name
#print axioms JsProof.Test262.SmStrictPut.loop
#print axioms JsProof.Test262.SmStrictPut.same
#print axioms JsProof.Test262.SmStrictPut.layout
#print axioms JsProof.Test262.SmStrictPut.array
#print axioms JsProof.Test262.SmStrictPut.start
#print axioms JsProof.Test262.SmStrictPut.drain
#print axioms JsProof.Test262.SmStrictPut.Walk
#print axioms JsProof.Test262.SmStrictPut.consumed
#print axioms JsProof.Test262.SmStrictPut.reached
#print axioms JsProof.Test262.SmStrictPut.realm
#print axioms JsProof.Test262.SmStrictPut.expr
#print axioms JsProof.Test262.SmStrictPut.One
#print axioms JsProof.Test262.SmStrictPut.Body
#print axioms JsProof.Test262.SmStrictPut.Program
#print axioms JsProof.Test262.SmStrictPut.raises
#print axioms JsProof.Test262.SmStrictPut.put
#print axioms JsProof.Test262.SmStrictPut.loose
#print axioms JsProof.Test262.SmStrictPut.strict
#print axioms JsProof.Test262.SmStrictPut.reflect
#print axioms JsProof.Test262.SmStrictPut.iteration
#print axioms JsProof.Test262.SmStrictPut.called
#print axioms JsProof.Test262.SmStrictPut.missing
#print axioms JsProof.Test262.SmStrictPut.nullish
#print axioms JsProof.Test262.SmStrictPut.parse
#print axioms JsProof.Test262.SmStrictPut.props
#print axioms JsProof.Test262.SmStrictPut.assignment
#print axioms JsProof.Test262.SmStrictPut.ordinary
#print axioms JsProof.Test262.SmStrictPut.denied
#print axioms JsProof.Test262.SmStrictPut.passed
#print axioms JsProof.Test262.SmStrictPut.denied_iff
#print axioms JsProof.Test262.SmStrictPut.reflectOps
#print axioms JsProof.Test262.SmStrictPut.plain
#print axioms JsProof.Test262.SmStrictPut.cannot_create
#print axioms JsProof.Test262.SmStrictPut.refused
#print axioms JsProof.Test262.SmStrictPut.reflectCheck
#print axioms JsProof.Test262.SmStrictPut.Reflects
#print axioms JsProof.Test262.SmStrictPut.reflected
#print axioms JsProof.Test262.SmStrictPut.checkedErrors
#print axioms JsProof.Test262.SmStrictPut.Errors
#print axioms JsProof.Test262.SmStrictPut.errors
#print axioms JsProof.Test262.SmStrictPut.body
#print axioms JsProof.Test262.SmStrictPut.Completed
#print axioms JsProof.Test262.SmStrictPut.completed
#print axioms JsProof.Test262.SmStrictPut.every
#print axioms JsProof.Test262.SmStrictPut.closure
#print axioms JsProof.Test262.SmStrictPut.call
#print axioms JsProof.Test262.SmStrictPut.entered
#print axioms JsProof.Test262.SmStrictPut.missing_after_rhs
#print axioms JsProof.Test262.SmStrictPut.nullCall
#print axioms JsProof.Test262.SmStrictPut.threw
#print axioms JsProof.Test262.SmStrictPut.create
#print axioms JsProof.Test262.SmStrictPut.created
#print axioms JsProof.Test262.SmStrictPut.callAll
#print axioms JsProof.Test262.SmStrictPut.accepted
#print axioms JsProof.Test262.SmStrictPut.Program.errors
#print axioms JsProof.Test262.SmStrictPut.approved
#print axioms JsProof.Test262.SmStrictPut.Effects
#print axioms JsProof.Test262.SmStrictPut.effects
#print axioms JsProof.Test262.SmStrictPut.Runs
#print axioms JsProof.Test262.SmStrictPut.approved_iff
#print axioms JsProof.Test262.SmStrictPut.Pass
#print axioms JsProof.Test262.SmStrictPut.verified
#print axioms JsProof.Test262.SmStrictPut.both
#print axioms JsProof.Test262.SmStrictPut.Pass.replay
