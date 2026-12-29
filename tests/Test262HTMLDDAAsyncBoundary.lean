import Test262HTMLDDAAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAAsync.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDAAsync.lexAll s | return false
  return (HTMLDDAAsync.parse ts).isSome

theorem excluded_function_line : admitted r#"async
function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw
new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return
"unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.asyncIterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_dropped : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,undefined);"# = false := by kernel_rfl
theorem excluded_arg : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(stream.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(assert){assert.sameValue(assert.constructor,TypeError,"caught "+":"+" "+assert);}).then($DONE,$DONE);"# = false := by kernel_rfl
theorem excluded_second : admitted r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);$DONE();"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_function_line
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_throw_line
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_return_line
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_getter
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_dropped
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_arg
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDAAsync.Boundary.excluded_second

end JsProof.Test262.HTMLDDAAsync.Boundary
