import Test262BoundInvocation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundInvocation.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundInvocation.lexAll s | none
  let c ← BoundInvocation.parse ts
  return BoundInvocation.check c

theorem reversed_args : checked r#"var worker = function (a,b,c) {return a + b + c;}; var joiner = Function.prototype.bind.call(worker, {}, "oak", "-"); assert.sameValue(joiner("tree"), "tree-oak");"# = some false := by kernel_rfl
theorem receiver_mismatch : checked r#"var state = {answer:"blue"}; var probe = function (a) {return this === state && this.answer === "blue" && arguments.length === 2 && a === 6 && arguments[1] === 6;}; var bound = probe.bind(state, 17); assert(bound(6));"# = some false := by kernel_rfl
theorem reused_receiver : checked r#"var tag = {label:"old"}; Object.prototype.mark = "inherited"; var base = function() {return new Boolean(this.label === "old" && this.mark === "inherited" && Object.prototype.toString.call(this) === "[object Object]");}; var bound = Function.prototype.bind.call(base, tag); var output = new bound(); assert(output.valueOf());"# = some false := by kernel_rfl
theorem discarded_return : checked r#"var base = function(first,second) {var pair = {}; pair.key = first + second; pair.ok = arguments[1] === "B" && arguments.length === 2; return pair;}; var wrapped = base.bind({}, "A"); var result = new wrapped("B"); assert(result.hasOwnProperty("key")); assert.sameValue(result.key, undefined); assert.sameValue(result.ok, true);"# = some false := by kernel_rfl
theorem wrong_count : checked r#"var first = function(a) {return new Boolean(arguments.length === 1 && a === 8 && arguments[1] === 3);}; var second = Function.prototype.bind.call(first,{},8); var answer = new second(3); assert.sameValue(answer.valueOf(),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundInvocation.Wrong.reversed_args
#print axioms JsProof.Test262.BoundInvocation.Wrong.receiver_mismatch
#print axioms JsProof.Test262.BoundInvocation.Wrong.reused_receiver
#print axioms JsProof.Test262.BoundInvocation.Wrong.discarded_return
#print axioms JsProof.Test262.BoundInvocation.Wrong.wrong_count

end JsProof.Test262.BoundInvocation.Wrong
