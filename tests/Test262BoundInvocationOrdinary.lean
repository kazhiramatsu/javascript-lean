import Test262BoundInvocation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundInvocation.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundInvocation.lexAll s | none
  let c ← BoundInvocation.parse ts
  return BoundInvocation.check c

theorem arg_order : checked r#"var worker = function (a,b,c) {return a + b + c;}; var joiner = Function.prototype.bind.call(worker, {}, "oak", "-"); assert.sameValue(joiner("tree"), "oak-tree");"# = some true := by kernel_rfl
theorem receiver_bound : checked r#"var state = {answer:"blue"}; var probe = function (a) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 17 && arguments[1] === 6;}; var bound = probe.bind(state, 17); assert(bound(6));"# = some true := by kernel_rfl
theorem new_target : checked r#"var tag = {label:"old"}; Object.prototype.mark = "inherited"; var base = function() {return new Boolean(this.label === undefined && this.mark === "inherited" && Object.prototype.toString.call(this) === "[object Object]");}; var bound = Function.prototype.bind.call(base, tag); var output = new bound(); assert(output.valueOf());"# = some true := by kernel_rfl
theorem fresh_return : checked r#"var base = function(first,second) {var pair = {}; pair.key = first + second; pair.ok = arguments[1] === "B" && arguments.length === 2; return pair;}; var wrapped = base.bind({}, "A"); var result = new wrapped("B"); assert(result.hasOwnProperty("key")); assert.sameValue(result.key, "AB"); assert.sameValue(result.ok, true);"# = some true := by kernel_rfl
theorem missing_param : checked r#"var take = function(first) { return typeof first === "undefined" && arguments.length === 0; }; var bound = Function.prototype.bind.call(take); assert(bound());"# = some true := by kernel_rfl
theorem box_tail : checked r#"var first = function(a) {return new Boolean(arguments.length === 2 && a === 8 && arguments[1] === 3);}; var second = Function.prototype.bind.call(first,{},8); var answer = new second(3); assert.sameValue(answer.valueOf(),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundInvocation.Ordinary.arg_order
#print axioms JsProof.Test262.BoundInvocation.Ordinary.receiver_bound
#print axioms JsProof.Test262.BoundInvocation.Ordinary.new_target
#print axioms JsProof.Test262.BoundInvocation.Ordinary.fresh_return
#print axioms JsProof.Test262.BoundInvocation.Ordinary.missing_param
#print axioms JsProof.Test262.BoundInvocation.Ordinary.box_tail

end JsProof.Test262.BoundInvocation.Ordinary
