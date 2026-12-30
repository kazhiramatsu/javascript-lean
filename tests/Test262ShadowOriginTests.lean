import Test262ShadowOrigin
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowOrigin.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : statement [⟨.word "assert",false⟩] = none := by kernel_rfl
example : prototype (wrapped 1 3 .constant) = some 1 := by kernel_rfl
example : owner "TypeError" [⟨.word "TypeError",false⟩] = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherShadowRealm=other.ShadowRealm;var yetAnother=$262.createRealm().global;var YetAnotherTypeError=yetAnother.TypeError;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);{let wrappedFunction=realm.evaluate('()=>{}');let wrappedFunction2=realm.evaluate('()=>globalThis');assert.throws(OtherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(OtherTypeError,()=>wrappedFunction2(),'second');}{let wrappedFunction=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>{}');let wrappedFunction2=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>globalThis');assert.throws(YetAnotherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(YetAnotherTypeError,()=>wrappedFunction2(),'second');}" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherShadowRealm=other.ShadowRealm;var OtherFunctionPrototype=other.Function.prototype;var yetAnother=$262.createRealm().global;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var YetAnotherFunctionPrototype=yetAnother.Function.prototype;var realm=Reflect.construct(OtherShadowRealm,[]);var checkArgWrapperFn=realm.evaluate('(x)=>{return Object.getPrototypeOf(x)===Function.prototype}')\nassert.sameValue(checkArgWrapperFn(()=>{}),true,'probe');var fn=realm.evaluate('()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),OtherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),OtherFunctionPrototype,'second');var fn=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),YetAnotherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),YetAnotherFunctionPrototype,'second');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherShadowRealm=other.ShadowRealm;var yetAnother=$262.createRealm().global;var YetAnotherTypeError=yetAnother.TypeError;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);{let wrappedFunction=realm.evaluate('()=>{}');let wrappedFunction2=realm.evaluate('()=>globalThis');assert.throws(YetAnotherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(OtherTypeError,()=>wrappedFunction2(),'second');}{let wrappedFunction=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>{}');let wrappedFunction2=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>globalThis');assert.throws(YetAnotherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(YetAnotherTypeError,()=>wrappedFunction2(),'second');}" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherShadowRealm=other.ShadowRealm;var OtherFunctionPrototype=other.Function.prototype;var yetAnother=$262.createRealm().global;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var YetAnotherFunctionPrototype=yetAnother.Function.prototype;var realm=Reflect.construct(OtherShadowRealm,[]);var checkArgWrapperFn=realm.evaluate('(x)=>{return Object.getPrototypeOf(x)===Function.prototype}')\nassert.sameValue(checkArgWrapperFn(()=>{}),true,'probe');var fn=realm.evaluate('()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),OtherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),YetAnotherFunctionPrototype,'second');var fn=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),YetAnotherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),YetAnotherFunctionPrototype,'second');" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherShadowRealm=other.ShadowRealm;var OtherFunctionPrototype=other.Function.prototype;var yetAnother=$262.createRealm().global;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var YetAnotherFunctionPrototype=yetAnother.Function.prototype;var realm=Reflect.construct(OtherShadowRealm,[]);var checkArgWrapperFn=realm.evaluate('(x)=>{return Object.getPrototypeOf(x)===Function.prototype}') assert.sameValue(checkArgWrapperFn(()=>{}),true,'probe');var fn=realm.evaluate('()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),OtherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),OtherFunctionPrototype,'second');var fn=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>{return ()=>{return 1}}');assert.sameValue(Object.getPrototypeOf(fn),YetAnotherFunctionPrototype,'first');assert.sameValue(Object.getPrototypeOf(fn()),YetAnotherFunctionPrototype,'second');" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','type');var other=$262.createRealm().global;var OtherTypeError=other.TypeError;var OtherShadowRealm=other.ShadowRealm;var yetAnother=$262.createRealm().global;var YetAnotherTypeError=yetAnother.TypeError;var YetAnotherShadowRealm=yetAnother.ShadowRealm;var realm=Reflect.construct(OtherShadowRealm,[]);{let wrappedFunction=realm.evaluate('()=>{}');let wrappedFunction2=realm.evaluate('()=>globalThis');assert.throws(OtherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(OtherTypeError,()=>wrappedFunction2(),'second');}{let wrappedFunction=YetAnotherShadowRealm.prototype.evaluate.call(other,'()=>{}');let wrappedFunction2=YetAnotherShadowRealm.prototype.evaluate.call(realm,'()=>globalThis');assert.throws(YetAnotherTypeError,()=>wrappedFunction(1,globalThis),'first');assert.throws(YetAnotherTypeError,()=>wrappedFunction2(),'second');}" = none := by kernel_rfl

end JsProof.Test262.ShadowOrigin.Tests

#print axioms JsProof.Test262.ShadowOrigin.Body
#print axioms JsProof.Test262.ShadowOrigin.F
#print axioms JsProof.Test262.ShadowOrigin.W
#print axioms JsProof.Test262.ShadowOrigin.proto
#print axioms JsProof.Test262.ShadowOrigin.prototype
#print axioms JsProof.Test262.ShadowOrigin.run
#print axioms JsProof.Test262.ShadowOrigin.stable
#print axioms JsProof.Test262.ShadowOrigin.callee
#print axioms JsProof.Test262.ShadowOrigin.home
#print axioms JsProof.Test262.ShadowOrigin.wrapped
#print axioms JsProof.Test262.ShadowOrigin.materialized
#print axioms JsProof.Test262.ShadowOrigin.Empty
#print axioms JsProof.Test262.ShadowOrigin.Return
#print axioms JsProof.Test262.ShadowOrigin.errors
#print axioms JsProof.Test262.ShadowOrigin.checked
#print axioms JsProof.Test262.ShadowOrigin.Fresh
#print axioms JsProof.Test262.ShadowOrigin.produced
#print axioms JsProof.Test262.ShadowOrigin.different
#print axioms JsProof.Test262.ShadowOrigin.constructor_unique
#print axioms JsProof.Test262.ShadowOrigin.Kind
#print axioms JsProof.Test262.ShadowOrigin.Program
#print axioms JsProof.Test262.ShadowOrigin.Kind.Expected
#print axioms JsProof.Test262.ShadowOrigin.Kind.Effect
#print axioms JsProof.Test262.ShadowOrigin.established
#print axioms JsProof.Test262.ShadowOrigin.Expected
#print axioms JsProof.Test262.ShadowOrigin.approved
#print axioms JsProof.Test262.ShadowOrigin.Observed
#print axioms JsProof.Test262.ShadowOrigin.approved_iff
#print axioms JsProof.Test262.ShadowOrigin.lex
#print axioms JsProof.Test262.ShadowOrigin.hostName
#print axioms JsProof.Test262.ShadowOrigin.prefixName
#print axioms JsProof.Test262.ShadowOrigin.alias
#print axioms JsProof.Test262.ShadowOrigin.setup
#print axioms JsProof.Test262.ShadowOrigin.construct
#print axioms JsProof.Test262.ShadowOrigin.codeAt
#print axioms JsProof.Test262.ShadowOrigin.owner
#print axioms JsProof.Test262.ShadowOrigin.throwsFrom
#print axioms JsProof.Test262.ShadowOrigin.errorBlock
#print axioms JsProof.Test262.ShadowOrigin.statement
#print axioms JsProof.Test262.ShadowOrigin.argument
#print axioms JsProof.Test262.ShadowOrigin.compareProto
#print axioms JsProof.Test262.ShadowOrigin.shapeBlock
#print axioms JsProof.Test262.ShadowOrigin.parse
#print axioms JsProof.Test262.ShadowOrigin.Pass
#print axioms JsProof.Test262.ShadowOrigin.verified
#print axioms JsProof.Test262.ShadowOrigin.Pass.replay
