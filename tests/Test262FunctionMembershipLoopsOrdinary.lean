import Test262FunctionMembershipLoops
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembershipLoops.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionMembershipLoops.lexAll s | none
  let c ← FunctionMembershipLoops.parse ts
  return FunctionMembershipLoops.check c

theorem zero_inner : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<0;i++){b=b&&x(t);}return b;}function z(){let f=0;let t=0;for(let i=0;i<2;i++)assert.sameValue(y(),true);}z();}"# = some true := by kernel_rfl
theorem short_circuit : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<3;i++){b=b&&x(t);}return b;}function z(){let f=0;let t=0;for(let i=0;i<4;i++)assert.sameValue(y(),false);}z();}"# = some true := by kernel_rfl
theorem early_install : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<4;i++){if(i==0)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==3)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,3);assert.sameValue(f,1);}"# = some true := by kernel_rfl
theorem two_switches : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = some true := by kernel_rfl
theorem single_hook : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}"# = some true := by kernel_rfl
theorem four_hooks : checked r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,d];for(let f of funcs)assert.sameValue(e instanceof f,true);for(let _ of Array(2)){for(let f of funcs)assert.sameValue(e instanceof f,true);}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.zero_inner
#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.short_circuit
#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.early_install
#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.two_switches
#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.single_hook
#print axioms JsProof.Test262.FunctionMembershipLoops.Ordinary.four_hooks

end JsProof.Test262.FunctionMembershipLoops.Ordinary
