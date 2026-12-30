import Test262ShadowEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowEffects.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : compute .times (asNum 20) (asNum 10) = some (asNum 200) := by kernel_rfl
example : recover (.number .nan) = none := by kernel_rfl
example : recover (.number .negZero) = none := by kernel_rfl
example : compute .times (asNum 1000000) (asNum 2) = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const blueFn=(x,y)=>x+y;const redWrappedFn=r.evaluate(`0,(blueWrappedFn,a,b,c)=>{return blueWrappedFn(a,b)*c;}`);assert.sameValue(redWrappedFn(blueFn,4,7,10),110);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const blueFn=(x,y)=>x+y;const redWrappedFn=r.evaluate(`function fn(wrapped1,wrapped2,wrapped3){if(wrapped1.x){return 1;}if(wrapped2.x){return 2;}if(wrapped3.x){return 3;}if(wrapped1===wrapped2){return 4;}if(wrapped3===fn){return 5;};return true;}fn.x='hidden';fn;`);assert.sameValue(redWrappedFn(blueFn,blueFn,redWrappedFn),true);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let myValue;function blueFn(x){myValue=x;return myValue;}const redFunction=r.evaluate(`var myValue=false;0,function(cb){cb('outer');return myValue;};`);assert.sameValue(redFunction(blueFn),false);assert.sameValue(myValue,'outer');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('x=>y=>x*y');const nestedWrapped=wrapped(7);const otherNestedWrapped=wrapped(8);assert.sameValue(otherNestedWrapped(4),32);assert.sameValue(nestedWrapped(7),49);assert.notSameValue(nestedWrapped,otherNestedWrapped,'not equal');" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('()=>{return 1;};');const secretObj={x:2};let received;const proxiedWrapped=new Proxy(wrapped,{apply(target,_,args){assert.sameValue(target,wrapped);received=args;return target({x:1});}});assert.throws(TypeError,()=>proxiedWrapped(secretObj),'fail');assert.sameValue(received[0],secretObj,'capture');assert.sameValue(received.length,1);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const blueFn=(x,y)=>x+y;const redWrappedFn=r.evaluate(`0,(blueWrappedFn,a,b,c)=>{return blueWrappedFn(a,b)*c;}`);assert.sameValue(redWrappedFn(blueFn,4,7,10),80);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const blueFn=(x,y)=>x+y;const redWrappedFn=r.evaluate(`function fn(wrapped1,wrapped2,wrapped3){if(wrapped1.x){return 1;}if(wrapped2.x){return 2;}if(wrapped3.x){return 3;}if(wrapped1===wrapped2){return 4;}if(wrapped3===wrapped3){return 5;};return true;}fn.x='hidden';fn;`);assert.sameValue(redWrappedFn(blueFn,blueFn,redWrappedFn),true);" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();let myValue;function blueFn(x){myValue=x;return myValue;}const redFunction=r.evaluate(`var myValue=false;0,function(cb){cb('outer');return myValue;};`);assert.sameValue(redFunction(blueFn),false);assert.sameValue(myValue,false);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('x=>y=>x*y');const nestedWrapped=wrapped(7);const otherNestedWrapped=wrapped(8);assert.sameValue(otherNestedWrapped(4),32);assert.sameValue(nestedWrapped(7),56);assert.notSameValue(nestedWrapped,otherNestedWrapped,'not equal');" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('()=>{return 1;};');const secretObj={x:2};let received;const proxiedWrapped=new Proxy(wrapped,{apply(target,_,args){assert.sameValue(target,wrapped);return target({x:1});}});assert.throws(TypeError,()=>proxiedWrapped(secretObj),'fail');assert.sameValue(received[0],secretObj,'capture');assert.sameValue(received.length,1);" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const wrapped=r.evaluate('()=>{return 1;};');const secretObj={x:2};let received;const proxiedWrapped=new Proxy(wrapped,{apply(target,_,args){assert.sameValue(target,wrapped);received=args;return target({x:1});}});assert.throws(TypeError,()=>proxiedWrapped(secretObj),'fail');assert.sameValue(received[0],secretObj,'capture');assert.sameValue(received.length,2);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof ShadowRealm.prototype.evaluate,'function','label');const r=new ShadowRealm();const blueFn=(x,y)=>x+y;const redWrappedFn=r.evaluate(`0,(blueWrappedFn,a,b,c)=>{return blueWrappedFn(a,b)*c;}`);assert.sameValue(redWrappedFn(blueFn,-0,7,10),110);" = some false := by kernel_rfl

end JsProof.Test262.ShadowEffects.Tests

#print axioms JsProof.Test262.ShadowEffects.Op
#print axioms JsProof.Test262.ShadowEffects.Op.eval
#print axioms JsProof.Test262.ShadowEffects.asNum
#print axioms JsProof.Test262.ShadowEffects.recover
#print axioms JsProof.Test262.ShadowEffects.recovered
#print axioms JsProof.Test262.ShadowEffects.compute
#print axioms JsProof.Test262.ShadowEffects.Correct
#print axioms JsProof.Test262.ShadowEffects.exact_result
#print axioms JsProof.Test262.ShadowEffects.Body
#print axioms JsProof.Test262.ShadowEffects.V
#print axioms JsProof.Test262.ShadowEffects.F
#print axioms JsProof.Test262.ShadowEffects.Cells
#print axioms JsProof.Test262.ShadowEffects.Cells.read
#print axioms JsProof.Test262.ShadowEffects.Cells.write
#print axioms JsProof.Test262.ShadowEffects.lexical
#print axioms JsProof.Test262.ShadowEffects.W
#print axioms JsProof.Test262.ShadowEffects.Answer
#print axioms JsProof.Test262.ShadowEffects.Invoke
#print axioms JsProof.Test262.ShadowEffects.record
#print axioms JsProof.Test262.ShadowEffects.xValue
#print axioms JsProof.Test262.ShadowEffects.checkRefs
#print axioms JsProof.Test262.ShadowEffects.new_identity
#print axioms JsProof.Test262.ShadowEffects.arithmetic
#print axioms JsProof.Test262.ShadowEffects.product
#print axioms JsProof.Test262.ShadowEffects.run
#print axioms JsProof.Test262.ShadowEffects.run_stable
#print axioms JsProof.Test262.ShadowEffects.blue
#print axioms JsProof.Test262.ShadowEffects.target
#print axioms JsProof.Test262.ShadowEffects.red
#print axioms JsProof.Test262.ShadowEffects.initial
#print axioms JsProof.Test262.ShadowEffects.prepared
#print axioms JsProof.Test262.ShadowEffects.scope
#print axioms JsProof.Test262.ShadowEffects.separation
#print axioms JsProof.Test262.ShadowEffects.formula
#print axioms JsProof.Test262.ShadowEffects.Formula
#print axioms JsProof.Test262.ShadowEffects.formula_correct
#print axioms JsProof.Test262.ShadowEffects.factory
#print axioms JsProof.Test262.ShadowEffects.saved
#print axioms JsProof.Test262.ShadowEffects.fresh_capture
#print axioms JsProof.Test262.ShadowEffects.calculated
#print axioms JsProof.Test262.ShadowEffects.Trap.Store
#print axioms JsProof.Test262.ShadowEffects.Trap.secret
#print axioms JsProof.Test262.ShadowEffects.Trap.plain
#print axioms JsProof.Test262.ShadowEffects.Trap.start
#print axioms JsProof.Test262.ShadowEffects.Trap.input
#print axioms JsProof.Test262.ShadowEffects.Trap.site
#print axioms JsProof.Test262.ShadowEffects.Trap.blocked
#print axioms JsProof.Test262.ShadowEffects.Trap.trap
#print axioms JsProof.Test262.ShadowEffects.Trap.machine
#print axioms JsProof.Test262.ShadowEffects.Trap.ending
#print axioms JsProof.Test262.ShadowEffects.Trap.Seen
#print axioms JsProof.Test262.ShadowEffects.Trap.trap_effects
#print axioms JsProof.Test262.ShadowEffects.Pair
#print axioms JsProof.Test262.ShadowEffects.start
#print axioms JsProof.Test262.ShadowEffects.first
#print axioms JsProof.Test262.ShadowEffects.second
#print axioms JsProof.Test262.ShadowEffects.third
#print axioms JsProof.Test262.ShadowEffects.Pair.Effect
#print axioms JsProof.Test262.ShadowEffects.Trace
#print axioms JsProof.Test262.ShadowEffects.Trace.Expected
#print axioms JsProof.Test262.ShadowEffects.Trace.Effect
#print axioms JsProof.Test262.ShadowEffects.retained
#print axioms JsProof.Test262.ShadowEffects.Program
#print axioms JsProof.Test262.ShadowEffects.approved
#print axioms JsProof.Test262.ShadowEffects.Observed
#print axioms JsProof.Test262.ShadowEffects.approved_iff
#print axioms JsProof.Test262.ShadowEffects.lex
#print axioms JsProof.Test262.ShadowEffects.lineArrow
#print axioms JsProof.Test262.ShadowEffects.checkedReturn
#print axioms JsProof.Test262.ShadowEffects.test
#print axioms JsProof.Test262.ShadowEffects.inspect
#print axioms JsProof.Test262.ShadowEffects.multiply
#print axioms JsProof.Test262.ShadowEffects.passed
#print axioms JsProof.Test262.ShadowEffects.scopes
#print axioms JsProof.Test262.ShadowEffects.initialized
#print axioms JsProof.Test262.ShadowEffects.applying
#print axioms JsProof.Test262.ShadowEffects.nested
#print axioms JsProof.Test262.ShadowEffects.trapping
#print axioms JsProof.Test262.ShadowEffects.row
#print axioms JsProof.Test262.ShadowEffects.parse
#print axioms JsProof.Test262.ShadowEffects.Pass
#print axioms JsProof.Test262.ShadowEffects.verified
#print axioms JsProof.Test262.ShadowEffects.Pass.replay
