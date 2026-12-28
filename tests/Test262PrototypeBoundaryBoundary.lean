import Test262PrototypeBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeBoundary.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (PrototypeBoundary.parse ts).isSome

theorem split_identity : admitted r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a)== =c,true);"# = false := by kernel_rfl
theorem loose_identity : admitted r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a)==c,true);"# = false := by kernel_rfl
theorem excluded_other_name : admitted r#"var pole=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(target,{});});"# = false := by kernel_rfl
theorem excluded_extra_call : admitted r#"var blocker=function(){noop();throw new Test262Error();};var pole=new Proxy({},{setPrototypeOf:blocker});assert.throws(Test262Error,function(){pole.__proto__=null;});"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"var blocker=function(){throw new Test262Error();};var pole=new Proxy({},{set:blocker});assert.throws(Test262Error,function(){pole.__proto__=null;});"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"var pole=new Proxy({},{setPrototypeOf:function(){throw
new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(pole,{});});"# = false := by kernel_rfl
theorem excluded_ordinary_link : admitted r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(a);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a),c);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var a={};var a=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a),c);"# = false := by kernel_rfl
theorem excluded_masked : admitted r#"var Proxy=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(pole,{});});"# = false := by kernel_rfl
theorem excluded_wrong_capture : admitted r#"var view=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').set;var pole=new Proxy({},{getPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){view.call(pole);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeBoundary.Boundary.split_identity
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.loose_identity
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_other_name
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_extra_call
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_throw_line
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_ordinary_link
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_alias
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_masked
#print axioms JsProof.Test262.PrototypeBoundary.Boundary.excluded_wrong_capture
end JsProof.Test262.PrototypeBoundary.Boundary
