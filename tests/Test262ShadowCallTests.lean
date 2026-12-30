import Test262ShadowCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowCall.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : invoke run 1 created (exposed (.ret .array)) .undef [] = none := by kernel_rfl
example : invoke run 2 created (exposed (.ret .array)) .undef [] =
    some (.thrown 0 .typeError, ⟨2,⟨[1],none⟩⟩) := by kernel_rfl
example : dispatch (invoke run 1) 2 created (inner (.constant .undef)) (.opaque .object)
    [.fn (inner .raise)] = some (.thrown 2 .typeError,created.fresh) := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const res=r.evaluate('function lol(){arguments=\"ok\";return arguments;}lol;');assert.sameValue(res(),'ok');const res2=r.evaluate('var public=1;3');assert.sameValue(res2,3);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const proxyCallable=r.evaluate('function fn(){return 20;}new Proxy(fn,{});');assert.sameValue(typeof proxyCallable,'function');assert.sameValue(proxyCallable(),20);assert.sameValue((new Proxy(proxyCallable,{}))(),20);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();r.evaluate('function fn(){return 1;}');const wrapped=r.evaluate('fn');const otherWrapped=r.evaluate('fn');assert.notSameValue(wrapped,otherWrapped);assert.sameValue(typeof wrapped,'function');assert.sameValue(typeof otherWrapped,'function');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('function fn(){return fn.secret;}fn.secret=\"g\";fn;');assert.sameValue(wrapped.secret,undefined);assert.sameValue(wrapped(),'g');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.sameValue(r.evaluate('(f)=>{try{f();}catch(e){if(e instanceof TypeError){return \"a\";}else{return e.toString();}}return \"b\";}')(()=>{throw Error('x');}),'a','pass');assert.throws(TypeError,()=>r.evaluate('()=>{throw new Error(\"y\");}')(),'second');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrappedFunction=r.evaluate('()=>{}');assert.sameValue(typeof wrappedFunction,'function');assert.throws(TypeError,()=>wrappedFunction(1,new Proxy({},{apply(){}})),'p');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.throws(TypeError,r.evaluate('()=>Object.create(null)'),'x');assert.throws(TypeError,r.evaluate('()=>[]'),'z');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.sameValue(typeof r.evaluate('(async function*(){})'),'function','g');assert.sameValue(typeof r.evaluate('new Proxy(()=>{},{apply(){}})'),'function','v');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const res=r.evaluate('function lol(){arguments=\"ok\";return arguments;}lol;');assert.sameValue(res(),'ok');const res2=r.evaluate('var public=1;3');assert.sameValue(res2,1);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();r.evaluate('function fn(){return 1;}');const wrapped=r.evaluate('fn');const otherWrapped=r.evaluate('unexpected');assert.notSameValue(wrapped,otherWrapped);assert.sameValue(typeof wrapped,'function');assert.sameValue(typeof otherWrapped,'function');" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const proxyCallable=r.evaluate('function fn(){return 20;}new Proxy(fn,{});');assert.sameValue(typeof proxyCallable,'function');assert.sameValue(proxyCallable(),2);assert.sameValue((new Proxy(proxyCallable,{}))(),20);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.sameValue(r.evaluate('(f)=>{try{f();}catch(e){if(e instanceof TypeError){return \"a\";}else{return e.toString();}}return \"b\";}')(()=>{throw\nError('x');}),'a','pass');assert.throws(TypeError,()=>r.evaluate('()=>{throw new Error(\"y\");}')(),'second');" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('function fn(){return fn.secret;}fn.secret=\"g\";fn;');assert.sameValue(wrapped.secret,'g');assert.sameValue(wrapped(),'g');" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.sameValue(typeof r.evaluate('(async\\nfunction*(){})'),'function','g');assert.sameValue(typeof r.evaluate('new Proxy(()=>{},{apply(){}})'),'function','v');" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrappedFunction=r.evaluate('()=>{}');assert.sameValue(typeof wrappedFunction,'function');assert.throws(TypeError,()=>wrappedFunction(2,new Proxy({},{apply(){}})),'p');" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();assert.throws(TypeError,r.evaluate('()=>Object.create(null)'),'x');assert.throws(TypeError,r.evaluate('()=>[]'),'z');foo();" = none := by kernel_rfl
example : inspect false "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const res=r.evaluate('function lol(){arguments=\"ok\";return arguments;}lol;');assert.sameValue(res(),'ok');const res2=r.evaluate('var public=1;3');assert.sameValue(res2,3);" = some false := by kernel_rfl

end JsProof.Test262.ShadowCall.Tests

#print axioms JsProof.Test262.ShadowCall.Realm
#print axioms JsProof.Test262.ShadowCall.Fn
#print axioms JsProof.Test262.ShadowCall.Fn.realm
#print axioms JsProof.Test262.ShadowCall.Fn.id
#print axioms JsProof.Test262.ShadowCall.Opaque
#print axioms JsProof.Test262.ShadowCall.Val
#print axioms JsProof.Test262.ShadowCall.Val.undef
#print axioms JsProof.Test262.ShadowCall.Val.num
#print axioms JsProof.Test262.ShadowCall.Fault
#print axioms JsProof.Test262.ShadowCall.Completion
#print axioms JsProof.Test262.ShadowCall.Completion.map
#print axioms JsProof.Test262.ShadowCall.World
#print axioms JsProof.Test262.ShadowCall.End
#print axioms JsProof.Test262.ShadowCall.World.fresh
#print axioms JsProof.Test262.ShadowCall.World.create
#print axioms JsProof.Test262.ShadowCall.transfer
#print axioms JsProof.Test262.ShadowCall.Transferred
#print axioms JsProof.Test262.ShadowCall.transfer_iff
#print axioms JsProof.Test262.ShadowCall.state_unchanged
#print axioms JsProof.Test262.ShadowCall.repeated
#print axioms JsProof.Test262.ShadowCall.reject_every_object
#print axioms JsProof.Test262.ShadowCall.transmit
#print axioms JsProof.Test262.ShadowCall.Sent
#print axioms JsProof.Test262.ShadowCall.transmit_iff
#print axioms JsProof.Test262.ShadowCall.Sent.before_receiver
#print axioms JsProof.Test262.ShadowCall.Call
#print axioms JsProof.Test262.ShadowCall.returning
#print axioms JsProof.Test262.ShadowCall.Returned
#print axioms JsProof.Test262.ShadowCall.returning_iff
#print axioms JsProof.Test262.ShadowCall.returning_retains
#print axioms JsProof.Test262.ShadowCall.copied_exception
#print axioms JsProof.Test262.ShadowCall.dispatch
#print axioms JsProof.Test262.ShadowCall.Dispatched
#print axioms JsProof.Test262.ShadowCall.dispatch_iff
#print axioms JsProof.Test262.ShadowCall.Dispatched.unique
#print axioms JsProof.Test262.ShadowCall.rejection_after_prefix
#print axioms JsProof.Test262.ShadowCall.Executor
#print axioms JsProof.Test262.ShadowCall.invoke
#print axioms JsProof.Test262.ShadowCall.Applies
#print axioms JsProof.Test262.ShadowCall.invoke_iff
#print axioms JsProof.Test262.ShadowCall.Extends
#print axioms JsProof.Test262.ShadowCall.Stable
#print axioms JsProof.Test262.ShadowCall.Dispatched.extends
#print axioms JsProof.Test262.ShadowCall.monotone
#print axioms JsProof.Test262.ShadowCall.Applies.unique
#print axioms JsProof.Test262.ShadowCall.Code
#print axioms JsProof.Test262.ShadowCall.Memo
#print axioms JsProof.Test262.ShadowCall.Memo.enter
#print axioms JsProof.Test262.ShadowCall.F
#print axioms JsProof.Test262.ShadowCall.V
#print axioms JsProof.Test262.ShadowCall.W
#print axioms JsProof.Test262.ShadowCall.readSecret
#print axioms JsProof.Test262.ShadowCall.hidden
#print axioms JsProof.Test262.ShadowCall.caughtResult
#print axioms JsProof.Test262.ShadowCall.callback
#print axioms JsProof.Test262.ShadowCall.run
#print axioms JsProof.Test262.ShadowCall.callback_stable
#print axioms JsProof.Test262.ShadowCall.run_stable
#print axioms JsProof.Test262.ShadowCall.initial
#print axioms JsProof.Test262.ShadowCall.inner
#print axioms JsProof.Test262.ShadowCall.exposed
#print axioms JsProof.Test262.ShadowCall.created
#print axioms JsProof.Test262.ShadowCall.exposed_iff
#print axioms JsProof.Test262.ShadowCall.rejected_argument
#print axioms JsProof.Test262.ShadowCall.rejected_return
#print axioms JsProof.Test262.ShadowCall.thrown_return
#print axioms JsProof.Test262.ShadowCall.local_catch
#print axioms JsProof.Test262.ShadowCall.transparent
#print axioms JsProof.Test262.ShadowCall.read_inner
#print axioms JsProof.Test262.ShadowCall.Form
#print axioms JsProof.Test262.ShadowCall.Form.target
#print axioms JsProof.Test262.ShadowCall.Form.base
#print axioms JsProof.Test262.ShadowCall.callable
#print axioms JsProof.Test262.ShadowCall.Test
#print axioms JsProof.Test262.ShadowCall.distinct
#print axioms JsProof.Test262.ShadowCall.twice_distinct
#print axioms JsProof.Test262.ShadowCall.evalStrict
#print axioms JsProof.Test262.ShadowCall.writeArguments
#print axioms JsProof.Test262.ShadowCall.publicVar
#print axioms JsProof.Test262.ShadowCall.no_leak
#print axioms JsProof.Test262.ShadowCall.Test.Expected
#print axioms JsProof.Test262.ShadowCall.Test.executes
#print axioms JsProof.Test262.ShadowCall.Test.realized
#print axioms JsProof.Test262.ShadowCall.Program
#print axioms JsProof.Test262.ShadowCall.approved
#print axioms JsProof.Test262.ShadowCall.Performed
#print axioms JsProof.Test262.ShadowCall.performed_iff
#print axioms JsProof.Test262.ShadowCall.Observed
#print axioms JsProof.Test262.ShadowCall.approved_iff
#print axioms JsProof.Test262.ShadowCall.lex
#print axioms JsProof.Test262.ShadowCall.sameHead
#print axioms JsProof.Test262.ShadowCall.finish
#print axioms JsProof.Test262.ShadowCall.expected
#print axioms JsProof.Test262.ShadowCall.readObject
#print axioms JsProof.Test262.ShadowCall.result
#print axioms JsProof.Test262.ShadowCall.argument
#print axioms JsProof.Test262.ShadowCall.readForm
#print axioms JsProof.Test262.ShadowCall.shape
#print axioms JsProof.Test262.ShadowCall.repeatedRows
#print axioms JsProof.Test262.ShadowCall.arguments
#print axioms JsProof.Test262.ShadowCall.declaration
#print axioms JsProof.Test262.ShadowCall.constant
#print axioms JsProof.Test262.ShadowCall.proxy
#print axioms JsProof.Test262.ShadowCall.hide
#print axioms JsProof.Test262.ShadowCall.twice
#print axioms JsProof.Test262.ShadowCall.sloppy
#print axioms JsProof.Test262.ShadowCall.catcher
#print axioms JsProof.Test262.ShadowCall.throwsArrow
#print axioms JsProof.Test262.ShadowCall.exception
#print axioms JsProof.Test262.ShadowCall.suite
#print axioms JsProof.Test262.ShadowCall.parse
#print axioms JsProof.Test262.ShadowCall.Pass
#print axioms JsProof.Test262.ShadowCall.verified
#print axioms JsProof.Test262.ShadowCall.Pass.replay
