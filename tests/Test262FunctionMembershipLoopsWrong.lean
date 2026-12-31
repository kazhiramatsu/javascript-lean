import Test262FunctionMembershipLoops
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembershipLoops.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionMembershipLoops.lexAll s | none
  let c ← FunctionMembershipLoops.parse ts
  return FunctionMembershipLoops.check c

theorem missed_first : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<1;i++){b=b&&x(t);}return b;}function z(){let f=0;let t=0;for(let i=0;i<2;i++)assert.sameValue(y(),true);}z();}"# = some false := by kernel_rfl
theorem unreachable : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<0;i++){b=b&&x(t);}return b;}function z(){let f=0;let t=0;for(let i=0;i<1;i++)assert.sameValue(y(),false);}z();}"# = some false := by kernel_rfl
theorem wrong_tail : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,2);}"# = some false := by kernel_rfl
theorem wrong_head : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,7);assert.sameValue(f,3);}"# = some false := by kernel_rfl
theorem right_before : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(1))assert.sameValue(b instanceof a,false);}"# = some false := by kernel_rfl
theorem right_after : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,false);for(let _ of Array(1))assert.sameValue(b instanceof a,true);}"# = some false := by kernel_rfl
theorem bad_later : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,d];for(let f of funcs)assert.sameValue(e instanceof f,true);for(let _ of Array(1)){for(let f of funcs)assert.sameValue(e instanceof f,false);}}"# = some false := by kernel_rfl
theorem bad_earlier : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,d];for(let f of funcs)assert.sameValue(e instanceof f,false);for(let _ of Array(1)){for(let f of funcs)assert.sameValue(e instanceof f,true);}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.missed_first
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.unreachable
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.wrong_tail
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.wrong_head
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.right_before
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.right_after
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.bad_later
#print axioms JsProof.Test262.FunctionMembershipLoops.Wrong.bad_earlier

end JsProof.Test262.FunctionMembershipLoops.Wrong
