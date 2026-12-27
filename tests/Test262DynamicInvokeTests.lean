import Test262DynamicInvoke
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.DynamicInvoke.Tests
private def body (args : String) :=
  "assert.throws(TypeError,()=>{import('./a.js')" ++ args ++ ";});"

private def graph (src : String) : List Modules.File := [⟨"root",src⟩,⟨"./a.js","// none"⟩]

theorem applied : ∀ strict, Pass strict (graph (body "(...[])" ++ body "`a${17}b`")) :=
  sound (by kernel_rfl)

theorem nonempty_spread : check (graph (body "(...[1])")) = false := by kernel_rfl

theorem mixed : ∀ strict, Pass strict
    (graph (body "(1,)" ++ body "()" ++ body "``" ++ body "`text`")) := sound (by kernel_rfl)
theorem no_probes : check (graph "") = false := by kernel_rfl
theorem plain_import : check (graph (body "")) = false := by kernel_rfl
theorem wrong_dependency : check [⟨"root",body "()"⟩,⟨"./b.js",""⟩] = false := by kernel_rfl
theorem namespace_then : check [⟨"root",body "()"⟩,⟨"./a.js","export function then(){}"⟩] =
    false := by kernel_rfl
theorem escaped : check (graph (body "`\\n`")) = false := by kernel_rfl
theorem missing_backtick : check (graph (body "`${7}")) = false := by kernel_rfl
theorem empty_hole : check (graph (body "`${}`")) = false := by kernel_rfl
theorem side_effect : check (graph (body "`${call()}`")) = false := by kernel_rfl
theorem broken_arrow : check (graph
    "assert.throws(TypeError,()\n=>{import('./a.js')();});") = false := by kernel_rfl
theorem wrong_class : check (graph
    "assert.throws(RangeError,()=>{import('./a.js')();});") = false := by kernel_rfl
theorem wrong_new : check (graph
    "assert.throws(TypeError,()=>{new import('./a.js').x;});") = false := by kernel_rfl
theorem after_call : check (graph (body "()" ++ "$DONE();")) = false := by kernel_rfl

end JsProof.Test262.DynamicInvoke.Tests

#print axioms JsProof.Test262.DynamicInvoke.Arguments
#print axioms JsProof.Test262.DynamicInvoke.Probe
#print axioms JsProof.Test262.DynamicInvoke.templateArray
#print axioms JsProof.Test262.DynamicInvoke.rawKey
#print axioms JsProof.Test262.DynamicInvoke.Template
#print axioms JsProof.Test262.DynamicInvoke.create
#print axioms JsProof.Test262.DynamicInvoke.frozen
#print axioms JsProof.Test262.DynamicInvoke.raw_link
#print axioms JsProof.Test262.DynamicInvoke.Parameter
#print axioms JsProof.Test262.DynamicInvoke.arguments
#print axioms JsProof.Test262.DynamicInvoke.spread_empty
#print axioms JsProof.Test262.DynamicInvoke.interpolation
#print axioms JsProof.Test262.DynamicInvoke.Target
#print axioms JsProof.Test262.DynamicInvoke.callable
#print axioms JsProof.Test262.DynamicInvoke.Completion
#print axioms JsProof.Test262.DynamicInvoke.invoke
#print axioms JsProof.Test262.DynamicInvoke.abrupt
#print axioms JsProof.Test262.DynamicInvoke.type_error
#print axioms JsProof.Test262.DynamicInvoke.answer
#print axioms JsProof.Test262.DynamicInvoke.reply
#print axioms JsProof.Test262.DynamicInvoke.Quiet
#print axioms JsProof.Test262.DynamicInvoke.start
#print axioms JsProof.Test262.DynamicInvoke.Quiet.allocate
#print axioms JsProof.Test262.DynamicInvoke.Replied
#print axioms JsProof.Test262.DynamicInvoke.Quiet.step
#print axioms JsProof.Test262.DynamicInvoke.Within
#print axioms JsProof.Test262.DynamicInvoke.Covers
#print axioms JsProof.Test262.DynamicInvoke.Settled
#print axioms JsProof.Test262.DynamicInvoke.Reached
#print axioms JsProof.Test262.DynamicInvoke.Quiet.replies
#print axioms JsProof.Test262.DynamicInvoke.increasing
#print axioms JsProof.Test262.DynamicInvoke.in_order
#print axioms JsProof.Test262.DynamicInvoke.chronological
#print axioms JsProof.Test262.DynamicInvoke.Quiet.complete
#print axioms JsProof.Test262.DynamicInvoke.basic
#print axioms JsProof.Test262.DynamicInvoke.valid
#print axioms JsProof.Test262.DynamicInvoke.send
#print axioms JsProof.Test262.DynamicInvoke.process
#print axioms JsProof.Test262.DynamicInvoke.Caught
#print axioms JsProof.Test262.DynamicInvoke.Asserts
#print axioms JsProof.Test262.DynamicInvoke.caught
#print axioms JsProof.Test262.DynamicInvoke.asserts
#print axioms JsProof.Test262.DynamicInvoke.count
#print axioms JsProof.Test262.DynamicInvoke.Ready
#print axioms JsProof.Test262.DynamicInvoke.initial
#print axioms JsProof.Test262.DynamicInvoke.answered
#print axioms JsProof.Test262.DynamicInvoke.extend
#print axioms JsProof.Test262.DynamicInvoke.Ready.next
#print axioms JsProof.Test262.DynamicInvoke.Ready.after
#print axioms JsProof.Test262.DynamicInvoke.Scan.segment
#print axioms JsProof.Test262.DynamicInvoke.Scan.Part
#print axioms JsProof.Test262.DynamicInvoke.Scan.template
#print axioms JsProof.Test262.DynamicInvoke.Scan.part
#print axioms JsProof.Test262.DynamicInvoke.Scan.Part.after
#print axioms JsProof.Test262.DynamicInvoke.Scan.Part.emit
#print axioms JsProof.Test262.DynamicInvoke.Scan.scan
#print axioms JsProof.Test262.DynamicInvoke.Scan.Scanned
#print axioms JsProof.Test262.DynamicInvoke.Scan.scanned
#print axioms JsProof.Test262.DynamicInvoke.Scan.tokens
#print axioms JsProof.Test262.DynamicInvoke.Scan.complete
#print axioms JsProof.Test262.DynamicInvoke.Scan.same
#print axioms JsProof.Test262.DynamicInvoke.Read.args
#print axioms JsProof.Test262.DynamicInvoke.Read.probe
#print axioms JsProof.Test262.DynamicInvoke.Read.script
#print axioms JsProof.Test262.DynamicInvoke.Read.Statements
#print axioms JsProof.Test262.DynamicInvoke.Read.statements
#print axioms JsProof.Test262.DynamicInvoke.Read.decode
#print axioms JsProof.Test262.DynamicInvoke.Read.Parsed
#print axioms JsProof.Test262.DynamicInvoke.Read.parsed
#print axioms JsProof.Test262.DynamicInvoke.check
#print axioms JsProof.Test262.DynamicInvoke.Fulfilled
#print axioms JsProof.Test262.DynamicInvoke.Completed
#print axioms JsProof.Test262.DynamicInvoke.Pass
#print axioms JsProof.Test262.DynamicInvoke.sound
#print axioms JsProof.Test262.DynamicInvoke.Completed.observed
#print axioms JsProof.Test262.DynamicInvoke.Tests.applied
#print axioms JsProof.Test262.DynamicInvoke.Tests.nonempty_spread
#print axioms JsProof.Test262.DynamicInvoke.Tests.mixed
#print axioms JsProof.Test262.DynamicInvoke.Tests.no_probes
#print axioms JsProof.Test262.DynamicInvoke.Tests.plain_import
#print axioms JsProof.Test262.DynamicInvoke.Tests.wrong_dependency
#print axioms JsProof.Test262.DynamicInvoke.Tests.namespace_then
#print axioms JsProof.Test262.DynamicInvoke.Tests.escaped
#print axioms JsProof.Test262.DynamicInvoke.Tests.missing_backtick
#print axioms JsProof.Test262.DynamicInvoke.Tests.empty_hole
#print axioms JsProof.Test262.DynamicInvoke.Tests.side_effect
#print axioms JsProof.Test262.DynamicInvoke.Tests.broken_arrow
#print axioms JsProof.Test262.DynamicInvoke.Tests.wrong_class
#print axioms JsProof.Test262.DynamicInvoke.Tests.wrong_new
#print axioms JsProof.Test262.DynamicInvoke.Tests.after_call
