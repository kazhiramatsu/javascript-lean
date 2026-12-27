import Test262IteratorBrand
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorBrand.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_object : accepted "var itr='two'[Symbol.iterator]();var child=Object.create(itr);assert.throws(TypeError,function(){itr.next();});" = false := by kernel_rfl

theorem excluded_alias : accepted "var itr='two'[Symbol.iterator]();var itr=Object.create(itr);assert.throws(TypeError,function(){child.next();});" = false := by kernel_rfl

theorem excluded_target : accepted "var itr=/./[Symbol.matchAll]('b');var child=Object.create(null);assert.throws(TypeError,function(){child.next();});" = false := by kernel_rfl

theorem excluded_argument : accepted "var itr='two'[Symbol.iterator]();var child=Object.create(itr);assert.throws(TypeError,function(){child.next(42);});" = false := by kernel_rfl

theorem excluded_wrong_proto : accepted "var itr=/./[Symbol.replace]('b');var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});" = false := by kernel_rfl

theorem excluded_global : accepted "var itr=/./g[Symbol.matchAll]('b');var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var proto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));var proto;var call=function(){proto.next.call(recv);};recv=42;assert.throws(TypeError,call,'brand');recv='ab';assert.throws(TypeError,call,'brand');recv=Symbol();assert.throws(TypeError,call,'brand');recv=null;assert.throws(TypeError,call,'brand');" = false := by kernel_rfl

theorem excluded_wrong_call : accepted "var proto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));var recv;var call=function(){proto.next.call(proto);};recv=42;assert.throws(TypeError,call,'brand');recv='ab';assert.throws(TypeError,call,'brand');recv=Symbol();assert.throws(TypeError,call,'brand');recv=null;assert.throws(TypeError,call,'brand');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var itr='two'[Symbol.iterator]();var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});it.next();" = false := by kernel_rfl

end JsProof.Test262.IteratorBrand.Boundary

#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_object
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_target
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_argument
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_wrong_proto
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_global
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.IteratorBrand.Boundary.excluded_trailing
