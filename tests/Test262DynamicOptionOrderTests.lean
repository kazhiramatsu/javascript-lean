import Test262DynamicOptionOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order.Tests
private def startLine := "var z=[]; import(z.push('x'),(z.push('y'),undefined))"
private def monitor := ".then(null,function(){});"
private def observeLog := "assert.sameValue(z.length,2);assert.sameValue(z[0],'x');assert.sameValue(z[1],'y');"
private def sourceLine := startLine ++ monitor ++ observeLog
private def file (s : String) : List Modules.File := [⟨"example.js",s⟩]

theorem order : ∀ strict, Order.Pass strict (file sourceLine) :=
  Order.sound (by kernel_rfl)

theorem unchecked : Order.check (file (startLine ++ ";" ++ observeLog)) = false := by
  kernel_rfl

theorem swallowed : Order.check (file (sourceLine ++ "$DONE();")) = false := by kernel_rfl
theorem extra : Order.check (file sourceLine ++ file "") = false := by kernel_rfl
theorem reverse_order : Order.check (file
    ("var z=[]; import(z.push('y'),(z.push('x'),undefined))" ++ monitor ++ observeLog)) =
      false := by kernel_rfl
theorem wrong_count : Order.check (file
    (startLine ++ monitor ++ "assert.sameValue(z.length,1);assert.sameValue(z[0],'x');assert.sameValue(z[1],'y');")) =
      false := by kernel_rfl
theorem missing_parens : Order.check (file
    ("var z=[]; import(z.push('x'),z.push('y'),undefined)" ++ monitor ++ observeLog)) =
      false := by kernel_rfl
theorem bad_reaction : Order.check (file
    (startLine ++ ".then(null,function(){throw 41;});" ++ observeLog)) = false := by kernel_rfl
theorem no_binding : Order.check (file
    ("var arr=[]; import(z.push('x'),(z.push('y'),undefined))" ++ monitor ++ observeLog)) =
      false := by kernel_rfl
theorem wrong_identifier : Order.check (file
    ("var assert=[]; import(assert.push('x'),(assert.push('y'),undefined))" ++ monitor ++ observeLog)) =
      false := by kernel_rfl

end JsProof.Test262.DynamicOption.Order.Tests

#print axioms JsProof.Test262.DynamicOption.Order.Store
#print axioms JsProof.Test262.DynamicOption.Order.payload
#print axioms JsProof.Test262.DynamicOption.Order.initial
#print axioms JsProof.Test262.DynamicOption.Order.one
#print axioms JsProof.Test262.DynamicOption.Order.two
#print axioms JsProof.Test262.DynamicOption.Order.unavailable
#print axioms JsProof.Test262.DynamicOption.Order.measure
#print axioms JsProof.Test262.DynamicOption.Order.store
#print axioms JsProof.Test262.DynamicOption.Order.ops
#print axioms JsProof.Test262.DynamicOption.Order.prepare
#print axioms JsProof.Test262.DynamicOption.Order.push
#print axioms JsProof.Test262.DynamicOption.Order.Pushed
#print axioms JsProof.Test262.DynamicOption.Order.pushed
#print axioms JsProof.Test262.DynamicOption.Order.push_first
#print axioms JsProof.Test262.DynamicOption.Order.push_next
#print axioms JsProof.Test262.DynamicOption.Order.Operands
#print axioms JsProof.Test262.DynamicOption.Order.operands
#print axioms JsProof.Test262.DynamicOption.Order.ordered
#print axioms JsProof.Test262.DynamicOption.Order.spelling
#print axioms JsProof.Test262.DynamicOption.Order.CallState
#print axioms JsProof.Test262.DynamicOption.Order.allocate
#print axioms JsProof.Test262.DynamicOption.Order.request
#print axioms JsProof.Test262.DynamicOption.Order.after
#print axioms JsProof.Test262.DynamicOption.Order.issued
#print axioms JsProof.Test262.DynamicOption.Order.pending
#print axioms JsProof.Test262.DynamicOption.Order.lookup
#print axioms JsProof.Test262.DynamicOption.Order.Log
#print axioms JsProof.Test262.DynamicOption.Order.final_log
#print axioms JsProof.Test262.DynamicOption.Order.Pool
#print axioms JsProof.Test262.DynamicOption.Order.refuse
#print axioms JsProof.Test262.DynamicOption.Order.install
#print axioms JsProof.Test262.DynamicOption.Order.notify
#print axioms JsProof.Test262.DynamicOption.Order.drain
#print axioms JsProof.Test262.DynamicOption.Order.Handled
#print axioms JsProof.Test262.DynamicOption.Order.tracked_then_removed
#print axioms JsProof.Test262.DynamicOption.Order.installed_first
#print axioms JsProof.Test262.DynamicOption.Order.handled
#print axioms JsProof.Test262.DynamicOption.Order.issued_and_handled
#print axioms JsProof.Test262.DynamicOption.Order.Program
#print axioms JsProof.Test262.DynamicOption.Order.append
#print axioms JsProof.Test262.DynamicOption.Order.observation
#print axioms JsProof.Test262.DynamicOption.Order.atIndex
#print axioms JsProof.Test262.DynamicOption.Order.script
#print axioms JsProof.Test262.DynamicOption.Order.decode
#print axioms JsProof.Test262.DynamicOption.Order.Parsed
#print axioms JsProof.Test262.DynamicOption.Order.parsed
#print axioms JsProof.Test262.DynamicOption.Order.Parsed.source
#print axioms JsProof.Test262.DynamicOption.Order.same
#print axioms JsProof.Test262.DynamicOption.Order.verify
#print axioms JsProof.Test262.DynamicOption.Order.Checked
#print axioms JsProof.Test262.DynamicOption.Order.verify_iff
#print axioms JsProof.Test262.DynamicOption.Order.check
#print axioms JsProof.Test262.DynamicOption.Order.Completed
#print axioms JsProof.Test262.DynamicOption.Order.Pass
#print axioms JsProof.Test262.DynamicOption.Order.sound
#print axioms JsProof.Test262.DynamicOption.Order.check_iff
#print axioms JsProof.Test262.DynamicOption.Order.Completed.preserves
#print axioms JsProof.Test262.DynamicOption.Order.Tests.order
#print axioms JsProof.Test262.DynamicOption.Order.Tests.unchecked
#print axioms JsProof.Test262.DynamicOption.Order.Tests.swallowed
#print axioms JsProof.Test262.DynamicOption.Order.Tests.extra
#print axioms JsProof.Test262.DynamicOption.Order.Tests.reverse_order
#print axioms JsProof.Test262.DynamicOption.Order.Tests.wrong_count
#print axioms JsProof.Test262.DynamicOption.Order.Tests.missing_parens
#print axioms JsProof.Test262.DynamicOption.Order.Tests.bad_reaction
#print axioms JsProof.Test262.DynamicOption.Order.Tests.no_binding
#print axioms JsProof.Test262.DynamicOption.Order.Tests.wrong_identifier
