import Test262BoundInvocation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundInvocation.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := BoundInvocation.lexAll s | return false
  return (BoundInvocation.parse ts).isSome

theorem excluded_param_collision : admitted r#"var state = {answer:"blue"}; var probe = function (state) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 17 && arguments[1] === 6;}; var bound = probe.bind(state, 17); assert(bound(6));"# = false := by kernel_rfl
theorem excluded_formal_repeat : admitted r#"var worker = function (a,b,a) {return a + b + c;}; var joiner = Function.prototype.bind.call(worker, {}, "oak", "-"); assert.sameValue(joiner("tree"), "oak-tree");"# = false := by kernel_rfl
theorem excluded_newline_return : admitted r#"var take = function(first) { return /*
*/ typeof first === "undefined" && arguments.length === 0; }; var bound = Function.prototype.bind.call(take); assert(bound());"# = false := by kernel_rfl
theorem excluded_unknown_binding : admitted r#"var worker = function (a,b,c) {return a + b + c;}; var joiner = Function.prototype.bind.call(mistaken, {}, "oak", "-"); assert.sameValue(joiner("tree"), "oak-tree");"# = false := by kernel_rfl
theorem excluded_wrong_invocation : admitted r#"var base = function(first,second) {var pair = {}; pair.key = first + second; pair.ok = arguments[1] === "B" && arguments.length === 2; return pair;}; var wrapped = base.bind({}, "A"); var result = new base("B"); assert(result.hasOwnProperty("key")); assert.sameValue(result.key, "AB"); assert.sameValue(result.ok, true);"# = false := by kernel_rfl
theorem excluded_shadow_method : admitted r#"var tag = {label:"old"}; Object.prototype.toString = "inherited"; var base = function() {return new Boolean(this.label === undefined && this.mark === "inherited" && Object.prototype.toString.call(this) === "[object Object]");}; var bound = Function.prototype.bind.call(base, tag); var output = new bound(); assert(output.valueOf());"# = false := by kernel_rfl
theorem excluded_spoofed_object : admitted r#"var state = {__proto__:"blue"}; var probe = function (a) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 17 && arguments[1] === 6;}; var bound = probe.bind(state, 17); assert(bound(6));"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var state = {answer:"blue"}; var probe = function (a) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 17 && arguments[1] === 6;}; var bound = probe.bind(,state, 17); assert(bound(6));"# = false := by kernel_rfl
theorem excluded_unparsed_tail : admitted r#"var state = {answer:"blue"}; var probe = function (a) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 17 && arguments[1] === 6;}; var bound = probe.bind(state, 17); assert(bound(6)); unknown();"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_param_collision
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_formal_repeat
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_newline_return
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_unknown_binding
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_wrong_invocation
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_shadow_method
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_spoofed_object
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_hole
#print axioms JsProof.Test262.BoundInvocation.Boundary.excluded_unparsed_tail

end JsProof.Test262.BoundInvocation.Boundary
