import Test262Reflexivity
import Test262DynamicLeaf

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicLeaf.Tests
private def sources (caller : String) : List Modules.File :=
  [⟨"./main.js",caller⟩,⟨"./leaf.js","// module"⟩]

private def good := "if (true) import('./leaf.js', {},);"
private def inside := "with (import('./leaf.js')) { assert.sameValue(then, Promise.prototype.then); assert.sameValue(constructor, Promise); }"

theorem active : ∀ strict, Pass strict (sources good) := both (by kernel_rfl)
theorem scope : Pass false (sources inside) := sound (by kernel_rfl)
theorem strict_scope : check true (sources inside) = false := by kernel_rfl


theorem hidden : check false (sources "if (false) import('./leaf.js');") = false := by kernel_rfl
theorem wrong_goal : check false (sources "import('./other.js');") = false := by kernel_rfl
theorem nonempty : check false [⟨"./main.js",good⟩,⟨"./leaf.js","throw new Error();"⟩] = false :=
  by kernel_rfl
theorem wrong_method : check false (sources
    "with (import('./leaf.js')) { assert.sameValue(then, Promise); assert.sameValue(constructor, Promise); }") = false :=
  by kernel_rfl

end JsProof.Test262.DynamicLeaf.Tests

#print axioms JsProof.Test262.DynamicActive.Target
#print axioms JsProof.Test262.DynamicActive.Form
#print axioms JsProof.Test262.DynamicActive.Program
#print axioms JsProof.Test262.DynamicActive.Form.surround
#print axioms JsProof.Test262.DynamicActive.Form.requiresSloppy
#print axioms JsProof.Test262.DynamicActive.Form.enabled
#print axioms JsProof.Test262.DynamicActive.Enters
#print axioms JsProof.Test262.DynamicActive.enabled_iff
#print axioms JsProof.Test262.DynamicActive.sloppy_allowed
#print axioms JsProof.Test262.DynamicActive.Read.Statement
#print axioms JsProof.Test262.DynamicActive.Read.boolean
#print axioms JsProof.Test262.DynamicActive.Read.expression
#print axioms JsProof.Test262.DynamicActive.Read.braces
#print axioms JsProof.Test262.DynamicActive.Read.branch
#print axioms JsProof.Test262.DynamicActive.Read.condition
#print axioms JsProof.Test262.DynamicActive.Read.counted
#print axioms JsProof.Test262.DynamicActive.Read.iteration
#print axioms JsProof.Test262.DynamicActive.Read.comparison
#print axioms JsProof.Test262.DynamicActive.Read.withScope
#print axioms JsProof.Test262.DynamicActive.Read.statement
#print axioms JsProof.Test262.DynamicActive.Read.parse
#print axioms JsProof.Test262.DynamicActive.Read.decode
#print axioms JsProof.Test262.DynamicActive.Read.Reads
#print axioms JsProof.Test262.DynamicActive.Read.decoded
#print axioms JsProof.Test262.DynamicActive.Intrinsic.ascii
#print axioms JsProof.Test262.DynamicActive.Intrinsic.key
#print axioms JsProof.Test262.DynamicActive.Intrinsic.plain
#print axioms JsProof.Test262.DynamicActive.Intrinsic.native
#print axioms JsProof.Test262.DynamicActive.Intrinsic.realm
#print axioms JsProof.Test262.DynamicActive.Intrinsic.noGetter
#print axioms JsProof.Test262.DynamicActive.Intrinsic.read
#print axioms JsProof.Test262.DynamicActive.Intrinsic.primitiveCall
#print axioms JsProof.Test262.DynamicActive.Intrinsic.conversion
#print axioms JsProof.Test262.DynamicActive.Intrinsic.promiseText
#print axioms JsProof.Test262.DynamicActive.Intrinsic.convert
#print axioms JsProof.Test262.DynamicActive.Intrinsic.tag
#print axioms JsProof.Test262.DynamicActive.Intrinsic.converted
#print axioms JsProof.Test262.DynamicActive.Intrinsic.conversion_steps
#print axioms JsProof.Test262.DynamicActive.Intrinsic.options
#print axioms JsProof.Test262.DynamicActive.Intrinsic.no_attributes
#print axioms JsProof.Test262.DynamicActive.Intrinsic.options_get
#print axioms JsProof.Test262.DynamicActive.Comparison
#print axioms JsProof.Test262.DynamicActive.Comparison.correct
#print axioms JsProof.Test262.DynamicActive.outside
#print axioms JsProof.Test262.DynamicActive.binding
#print axioms JsProof.Test262.DynamicActive.Target.reference
#print axioms JsProof.Test262.DynamicActive.withBindings
#print axioms JsProof.Test262.DynamicActive.Form.tests
#print axioms JsProof.Test262.DynamicActive.Form.expected
#print axioms JsProof.Test262.DynamicActive.Form.correct
#print axioms JsProof.Test262.DynamicActive.prototype_bindings
#print axioms JsProof.Test262.DynamicActive.with_ok
#print axioms JsProof.Test262.DynamicActive.with_pass
#print axioms JsProof.Test262.DynamicActive.with_failed
#print axioms JsProof.Test262.DynamicActive.Argument
#print axioms JsProof.Test262.DynamicActive.Argument.asText
#print axioms JsProof.Test262.DynamicActive.Argument.specifier
#print axioms JsProof.Test262.DynamicActive.coercion
#print axioms JsProof.Test262.DynamicActive.Request
#print axioms JsProof.Test262.DynamicActive.Tasks
#print axioms JsProof.Test262.DynamicActive.Batch
#print axioms JsProof.Test262.DynamicActive.capability
#print axioms JsProof.Test262.DynamicActive.submit
#print axioms JsProof.Test262.DynamicActive.dispatched
#print axioms JsProof.Test262.DynamicActive.issue
#print axioms JsProof.Test262.DynamicActive.ordinary
#print axioms JsProof.Test262.DynamicActive.schedule
#print axioms JsProof.Test262.DynamicActive.scheduled
#print axioms JsProof.Test262.DynamicActive.names
#print axioms JsProof.Test262.DynamicActive.names_eq
#print axioms JsProof.Test262.DynamicActive.scheduled_names
#print axioms JsProof.Test262.DynamicActive.fresh
#print axioms JsProof.Test262.DynamicActive.Form.finish
#print axioms JsProof.Test262.DynamicActive.Form.completion
#print axioms JsProof.Test262.DynamicActive.Snapshot
#print axioms JsProof.Test262.DynamicActive.Program.script
#print axioms JsProof.Test262.DynamicActive.Program.snapshot
#print axioms JsProof.Test262.DynamicActive.Program.allowed
#print axioms JsProof.Test262.DynamicActive.alwaysChecked
#print axioms JsProof.Test262.DynamicActive.once
#print axioms JsProof.Test262.DynamicActive.finished
#print axioms JsProof.Test262.DynamicActive.allowed_sloppy
#print axioms JsProof.Test262.DynamicActive.Entered
#print axioms JsProof.Test262.DynamicActive.entered
#print axioms JsProof.Test262.DynamicActive.host
#print axioms JsProof.Test262.DynamicActive.noThen
#print axioms JsProof.Test262.DynamicActive.loaded
#print axioms JsProof.Test262.DynamicActive.target
#print axioms JsProof.Test262.DynamicActive.Available
#print axioms JsProof.Test262.DynamicActive.available
#print axioms JsProof.Test262.DynamicActive.Host
#print axioms JsProof.Test262.DynamicActive.Answer
#print axioms JsProof.Test262.DynamicActive.Reply
#print axioms JsProof.Test262.DynamicActive.respond
#print axioms JsProof.Test262.DynamicActive.prepare
#print axioms JsProof.Test262.DynamicActive.Reply.result
#print axioms JsProof.Test262.DynamicActive.deliver
#print axioms JsProof.Test262.DynamicActive.ready
#print axioms JsProof.Test262.DynamicActive.resolved
#print axioms JsProof.Test262.DynamicActive.empty
#print axioms JsProof.Test262.DynamicActive.refused
#print axioms JsProof.Test262.DynamicActive.missingExpr
#print axioms JsProof.Test262.DynamicActive.layered
#print axioms JsProof.Test262.DynamicActive.okName
#print axioms JsProof.Test262.DynamicActive.prepared
#print axioms JsProof.Test262.DynamicActive.prepared_layers
#print axioms JsProof.Test262.DynamicActive.prepared_empty
#print axioms JsProof.Test262.DynamicActive.Finishes
#print axioms JsProof.Test262.DynamicActive.settledOne
#print axioms JsProof.Test262.DynamicActive.one
#print axioms JsProof.Test262.DynamicLeaf.condition
#print axioms JsProof.Test262.DynamicLeaf.check
#print axioms JsProof.Test262.DynamicLeaf.Success
#print axioms JsProof.Test262.DynamicLeaf.Pass
#print axioms JsProof.Test262.DynamicLeaf.single
#print axioms JsProof.Test262.DynamicLeaf.casesOf
#print axioms JsProof.Test262.DynamicLeaf.sound
#print axioms JsProof.Test262.DynamicLeaf.both
#print axioms JsProof.Test262.DynamicLeaf.Tests.active
#print axioms JsProof.Test262.DynamicLeaf.Tests.scope
#print axioms JsProof.Test262.DynamicLeaf.Tests.strict_scope
#print axioms JsProof.Test262.DynamicLeaf.Tests.hidden
#print axioms JsProof.Test262.DynamicLeaf.Tests.wrong_goal
#print axioms JsProof.Test262.DynamicLeaf.Tests.nonempty
#print axioms JsProof.Test262.DynamicLeaf.Tests.wrong_method
