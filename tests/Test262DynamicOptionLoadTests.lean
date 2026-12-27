import Test262Reflexivity
import Test262DynamicOptionImmediate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Tests

private def jsFile : Modules.File := ⟨"./2nd-param_FIXTURE.js","// header\nexport default 41;"⟩
private def jsonFile : Modules.File := ⟨"./2nd-param_FIXTURE.json","41\n"⟩
private def invoke := ".then(function(ns){assert.sameValue(ns.default,41);}).then($DONE,$DONE);"
private def graph (s : String) (dep : Modules.File := jsFile) : List Modules.File :=
  [⟨"main",s ++ invoke⟩,dep]

private def awaitSource := "(async function(){return import('./2nd-param_FIXTURE.js',await undefined);}())"

theorem outer : ∀ strict, Load.Pass strict (graph awaitSource) := Load.both (by kernel_rfl)

theorem numericJSON : (Load.load jsonFile).isSome = true := by kernel_rfl

private def sloppySource := "var yield;import('./2nd-param_FIXTURE.js',yield)"
private def pairStart := "Promise.all([import('./2nd-param_FIXTURE.js',{}),import('./2nd-param_FIXTURE.js',{with:undefined}),]).then(function(q){assert.sameValue(q[0].default,41);assert.sameValue(q[1].default,"
private def twice (expected : String) : List Modules.File :=
  [⟨"main",pairStart ++ expected ++ ");}).then($DONE,$DONE);"⟩,jsFile]

theorem pair_ok : ∀ strict, Load.Pass strict (twice "41") := Load.both (by kernel_rfl)
theorem wrong_second : Load.check true (twice "42") = false := by kernel_rfl
theorem sloppy : Load.Pass false (graph sloppySource) := Load.sound (by kernel_rfl)
theorem bound_yield : Load.check true (graph sloppySource) = false := by kernel_rfl

theorem missing_body : Load.check true (graph "import('./2nd-param_FIXTURE.js',") = false :=
  by kernel_rfl
theorem return_break : Load.check true
    (graph "(async function(){return\nimport('./2nd-param_FIXTURE.js',await undefined);}())") =
      false := by kernel_rfl
theorem return_alias : Load.check true
    (graph "(async function(){return import('./2nd-param_FIXTURE.js',await globalThis);}())") =
      false := by kernel_rfl
theorem wrong_file : Load.check true (graph awaitSource jsonFile) = false := by kernel_rfl
theorem no_attributes : Load.check true
    (graph "import('./2nd-param_FIXTURE.json',)" jsonFile) = false := by kernel_rfl
theorem foreign_file : Load.check true
    (graph "import('./2nd-param_FIXTURE_2.js',)" ⟨"./2nd-param_FIXTURE_2.js",jsFile.source⟩) =
      false := by kernel_rfl
theorem extra_statement : Load.check true
    (graph awaitSource ⟨jsFile.name,"export default 41; throw 42;"⟩) = false := by kernel_rfl
theorem changed_export : Load.check true
    (graph awaitSource ⟨jsFile.name,"export default 40;"⟩) = false := by kernel_rfl
theorem incomplete_json : (Load.load ⟨jsonFile.name,"41 42"⟩).isSome = false := by kernel_rfl
theorem extra_dep : Load.check true (graph awaitSource ++ [jsonFile]) = false := by kernel_rfl
theorem log_key : Form.sync (Form.log (.logging 1 [])) (.logging 1 []) = false :=
  by kernel_rfl
theorem index : Form.sync (Form.log (.logging 2 (ascii "type"))) (.logging 2 (ascii "type")) =
    false := by kernel_rfl

end JsProof.Test262.DynamicOption.Load.Tests

#print axioms JsProof.Test262.DynamicOption.Load.format
#print axioms JsProof.Test262.DynamicOption.Load.js
#print axioms JsProof.Test262.DynamicOption.Load.number
#print axioms JsProof.Test262.DynamicOption.Load.sourceCode
#print axioms JsProof.Test262.DynamicOption.Load.database
#print axioms JsProof.Test262.DynamicOption.Load.Namespace
#print axioms JsProof.Test262.DynamicOption.Load.load
#print axioms JsProof.Test262.DynamicOption.Load.Namespace.src
#print axioms JsProof.Test262.DynamicOption.Load.Namespace.db
#print axioms JsProof.Test262.DynamicOption.Load.Loaded
#print axioms JsProof.Test262.DynamicOption.Load.loaded
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Reaction
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Engine
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Slots
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Slots.insert
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Slots.complete
#print axioms JsProof.Test262.DynamicOption.Load.Pair.in_order
#print axioms JsProof.Test262.DynamicOption.Load.Pair.begin
#print axioms JsProof.Test262.DynamicOption.Load.Pair.arrayValue
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Partial
#print axioms JsProof.Test262.DynamicOption.Load.Pair.collect
#print axioms JsProof.Test262.DynamicOption.Load.Pair.ready
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Report
#print axioms JsProof.Test262.DynamicOption.Load.Pair.after
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Collected
#print axioms JsProof.Test262.DynamicOption.Load.Pair.Reported
#print axioms JsProof.Test262.DynamicOption.Load.Pair.scheduled
#print axioms JsProof.Test262.DynamicOption.Load.Pair.reported
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.resume
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.use
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.notify
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.launch
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.suspended
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.pop
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.unwind
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.deferred
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.publish
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.subscribe
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.ready
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.Adopted
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.adopted
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.after
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.Reported
#print axioms JsProof.Test262.DynamicOption.Load.Adopt.reported
#print axioms JsProof.Test262.DynamicOption.Load.Form
#print axioms JsProof.Test262.DynamicOption.Load.Program
#print axioms JsProof.Test262.DynamicOption.Load.Form.allowed
#print axioms JsProof.Test262.DynamicOption.Load.undefined
#print axioms JsProof.Test262.DynamicOption.Load.emptyObject
#print axioms JsProof.Test262.DynamicOption.Load.testIn
#print axioms JsProof.Test262.DynamicOption.Load.shortCircuit
#print axioms JsProof.Test262.DynamicOption.Load.Phase
#print axioms JsProof.Test262.DynamicOption.Load.Form.begin
#print axioms JsProof.Test262.DynamicOption.Load.Suspension
#print axioms JsProof.Test262.DynamicOption.Load.pause
#print axioms JsProof.Test262.DynamicOption.Load.Suspension.resume
#print axioms JsProof.Test262.DynamicOption.Load.unassigned
#print axioms JsProof.Test262.DynamicOption.Load.Form.log
#print axioms JsProof.Test262.DynamicOption.Load.reads
#print axioms JsProof.Test262.DynamicOption.Load.Form.sync
#print axioms JsProof.Test262.DynamicOption.Load.Form.extraAssertions
#print axioms JsProof.Test262.DynamicOption.Load.Program.requests
#print axioms JsProof.Test262.DynamicOption.Load.Program.assertions
#print axioms JsProof.Test262.DynamicOption.Load.Program.first
#print axioms JsProof.Test262.DynamicOption.Load.second
#print axioms JsProof.Test262.DynamicOption.Load.both_empty
#print axioms JsProof.Test262.DynamicOption.Load.skip_symbols
#print axioms JsProof.Test262.DynamicOption.Load.read_once
#print axioms JsProof.Test262.DynamicOption.Load.Attributes
#print axioms JsProof.Test262.DynamicOption.Load.expected
#print axioms JsProof.Test262.DynamicOption.Load.issue
#print axioms JsProof.Test262.DynamicOption.Load.Issued
#print axioms JsProof.Test262.DynamicOption.Load.issued
#print axioms JsProof.Test262.DynamicOption.Load.Form.additional
#print axioms JsProof.Test262.DynamicOption.Load.Form.More
#print axioms JsProof.Test262.DynamicOption.Load.additional_issued
#print axioms JsProof.Test262.DynamicOption.Load.launch
#print axioms JsProof.Test262.DynamicOption.Load.Launched
#print axioms JsProof.Test262.DynamicOption.Load.launched
#print axioms JsProof.Test262.DynamicOption.Load.paired_request
#print axioms JsProof.Test262.DynamicOption.Load.logged_once
#print axioms JsProof.Test262.DynamicOption.Load.Read.Parse
#print axioms JsProof.Test262.DynamicOption.Load.Read.prefixCall
#print axioms JsProof.Test262.DynamicOption.Load.Read.checkDefault
#print axioms JsProof.Test262.DynamicOption.Load.Read.handler
#print axioms JsProof.Test262.DynamicOption.Load.Read.endHandler
#print axioms JsProof.Test262.DynamicOption.Load.Read.observe
#print axioms JsProof.Test262.DynamicOption.Load.Read.finish
#print axioms JsProof.Test262.DynamicOption.Load.Read.plain
#print axioms JsProof.Test262.DynamicOption.Load.Read.awaitName
#print axioms JsProof.Test262.DynamicOption.Load.Read.yieldName
#print axioms JsProof.Test262.DynamicOption.Load.Read.initializerLoop
#print axioms JsProof.Test262.DynamicOption.Load.Read.yielding
#print axioms JsProof.Test262.DynamicOption.Load.Read.awaiting
#print axioms JsProof.Test262.DynamicOption.Load.Read.pair
#print axioms JsProof.Test262.DynamicOption.Load.Read.basicStart
#print axioms JsProof.Test262.DynamicOption.Load.Read.descriptor
#print axioms JsProof.Test262.DynamicOption.Load.Read.filteredSetup
#print axioms JsProof.Test262.DynamicOption.Load.Read.typeSetup
#print axioms JsProof.Test262.DynamicOption.Load.Read.ownKeys
#print axioms JsProof.Test262.DynamicOption.Load.Read.own
#print axioms JsProof.Test262.DynamicOption.Load.Read.filteredTraps
#print axioms JsProof.Test262.DynamicOption.Load.Read.typeTraps
#print axioms JsProof.Test262.DynamicOption.Load.Read.withProxy
#print axioms JsProof.Test262.DynamicOption.Load.Read.filtered
#print axioms JsProof.Test262.DynamicOption.Load.Read.logged
#print axioms JsProof.Test262.DynamicOption.Load.Read.proxy
#print axioms JsProof.Test262.DynamicOption.Load.Read.script
#print axioms JsProof.Test262.DynamicOption.Load.Read.decode
#print axioms JsProof.Test262.DynamicOption.Load.Read.Parsed
#print axioms JsProof.Test262.DynamicOption.Load.Read.parsed
#print axioms JsProof.Test262.DynamicOption.Load.Read.weak
#print axioms JsProof.Test262.DynamicOption.Load.Read.no_strict_yield
#print axioms JsProof.Test262.DynamicOption.Load.equal
#print axioms JsProof.Test262.DynamicOption.Load.Program.evaluate
#print axioms JsProof.Test262.DynamicOption.Load.Verified
#print axioms JsProof.Test262.DynamicOption.Load.verified
#print axioms JsProof.Test262.DynamicOption.Load.Route
#print axioms JsProof.Test262.DynamicOption.Load.Form.route
#print axioms JsProof.Test262.DynamicOption.Load.Form.result
#print axioms JsProof.Test262.DynamicOption.Load.Observation
#print axioms JsProof.Test262.DynamicOption.Load.observation
#print axioms JsProof.Test262.DynamicOption.Load.Delivered
#print axioms JsProof.Test262.DynamicOption.Load.delivered
#print axioms JsProof.Test262.DynamicOption.Load.Delivered.exact
#print axioms JsProof.Test262.DynamicOption.Load.once
#print axioms JsProof.Test262.DynamicOption.Load.replay
#print axioms JsProof.Test262.DynamicOption.Load.check
#print axioms JsProof.Test262.DynamicOption.Load.Completed
#print axioms JsProof.Test262.DynamicOption.Load.Pass
#print axioms JsProof.Test262.DynamicOption.Load.sound
#print axioms JsProof.Test262.DynamicOption.Load.both
#print axioms JsProof.Test262.DynamicOption.Load.Completed.readDefault
#print axioms JsProof.Test262.DynamicOption.Load.Completed.quiet
#print axioms JsProof.Test262.DynamicOption.Load.Immediate
#print axioms JsProof.Test262.DynamicOption.Load.pending_terminal
#print axioms JsProof.Test262.DynamicOption.Load.Launched.immediate_result
#print axioms JsProof.Test262.DynamicOption.Load.Completed.before_jobs
#print axioms JsProof.Test262.DynamicOption.Load.Completed.before_resume
#print axioms JsProof.Test262.DynamicOption.Load.Tests.outer
#print axioms JsProof.Test262.DynamicOption.Load.Tests.numericJSON
#print axioms JsProof.Test262.DynamicOption.Load.Tests.pair_ok
#print axioms JsProof.Test262.DynamicOption.Load.Tests.wrong_second
#print axioms JsProof.Test262.DynamicOption.Load.Tests.sloppy
#print axioms JsProof.Test262.DynamicOption.Load.Tests.bound_yield
#print axioms JsProof.Test262.DynamicOption.Load.Tests.missing_body
#print axioms JsProof.Test262.DynamicOption.Load.Tests.return_break
#print axioms JsProof.Test262.DynamicOption.Load.Tests.return_alias
#print axioms JsProof.Test262.DynamicOption.Load.Tests.wrong_file
#print axioms JsProof.Test262.DynamicOption.Load.Tests.no_attributes
#print axioms JsProof.Test262.DynamicOption.Load.Tests.foreign_file
#print axioms JsProof.Test262.DynamicOption.Load.Tests.extra_statement
#print axioms JsProof.Test262.DynamicOption.Load.Tests.changed_export
#print axioms JsProof.Test262.DynamicOption.Load.Tests.incomplete_json
#print axioms JsProof.Test262.DynamicOption.Load.Tests.extra_dep
#print axioms JsProof.Test262.DynamicOption.Load.Tests.log_key
#print axioms JsProof.Test262.DynamicOption.Load.Tests.index
