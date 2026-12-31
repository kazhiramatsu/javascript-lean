import Test262FunctionMembershipLoops
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembershipLoops.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionMembershipLoops.lexAll s | return false
  return (FunctionMembershipLoops.parse ts).isSome

theorem excluded_header : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}0;"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];let Symbol={};{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,d];for(let f of funcs)assert.sameValue(e instanceof f,true);for(let _ of Array(2)){for(let f of funcs)assert.sameValue(e instanceof f,true);}}{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}"# = false := by kernel_rfl
theorem excluded_operand : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(a instanceof b,true);for(let _ of Array(2))assert.sameValue(b instanceof a,true);}"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()/*
*/=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,d];for(let f of funcs)assert.sameValue(e instanceof f,true);for(let _ of Array(2)){for(let f of funcs)assert.sameValue(e instanceof f,true);}}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<3;i++){b=b&&x(t);}return
b;}function z(){let f=0;let t=0;for(let i=0;i<4;i++)assert.sameValue(y(),false);}z();}"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f
++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = false := by kernel_rfl
theorem excluded_index : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function Test(){this.x=1;}Object.defineProperty(Test,Symbol.hasInstance,{writable:true,value:()=>false});function x(t){return t instanceof Test;}function y(){let t=new Test;let b=true;for(let i=0;i<3;i
++){b=b&&x(t);}return b;}function z(){let f=0;let t=0;for(let i=0;i<4;i++)assert.sameValue(y(),false);}z();}"# = false := by kernel_rfl
theorem excluded_comparison : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i===1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=Function.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.prototype=a.prototype;return b;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = false := by kernel_rfl
theorem excluded_sparse : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};Object.defineProperty(a,Symbol.hasInstance,{writable:true,value:()=>true});assert.sameValue(b instanceof a,true);for(let _ of Array(2,2))assert.sameValue(b instanceof a,true);}"# = false := by kernel_rfl
theorem excluded_hooks : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){};function b(){};function c(){};function d(){};function e(){};Object.defineProperty(a,Symbol.hasInstance,{value:()=>true});Object.defineProperty(b,Symbol.hasInstance,{value:()=>true});Object.defineProperty(c,Symbol.hasInstance,{value:()=>true});Object.defineProperty(d,Symbol.hasInstance,{value:()=>true});let funcs=[a,b,c,b];for(let f of funcs)assert.sameValue(e instanceof f,true);for(let _ of Array(2)){for(let f of funcs)assert.sameValue(e instanceof f,true);}}"# = false := by kernel_rfl
theorem excluded_identity : admitted r#"const OriginalHasInstance=Function.prototype[Symbol.hasInstance];{function a(){function b(){};b.__proto__=a.prototype;return a;};let c=new a();let t=0;let f=0;let e=0;for(let i=0;i<9;i++){if(i==1)Object.defineProperty(a.prototype,Symbol.hasInstance,{writable:true,value:()=>true});if(i==7)Object.setPrototypeOf(c,Function.prototype);if(1 instanceof c){t++;}else{f++;}}assert.sameValue(t,6);assert.sameValue(f,3);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_header
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_repeated
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_swapped
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_operand
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_line
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_postfix
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_index
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_comparison
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_mutation
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_unrelated
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_sparse
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_hooks
#print axioms JsProof.Test262.FunctionMembershipLoops.Boundary.excluded_identity

end JsProof.Test262.FunctionMembershipLoops.Boundary
