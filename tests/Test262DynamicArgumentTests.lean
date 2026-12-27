import Test262Reflexivity
import Test262DynamicArgument

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Tests

private def source := "let base = './'; const suffix = 'book.js'; async function readOnce() { const z = await import(base += suffix); assert.sameValue(z.alt, 'read'); assert.sameValue(z.default, 7); } asyncTest(readOnce);"
private def dependency := "export var item = 'read'; export { item as alt } from './book.js'; export default 7;"
private def files : List Modules.File := [⟨"./main.js",source⟩,⟨"./book.js",dependency⟩]

theorem valid : ∀ strict, Pass strict files := both (by kernel_rfl)

private def restricted : List Modules.File := [
  ⟨"./main.js","const obj = {x: 1}; Object.freeze(obj); const item = './book.js'; async function readOnce() { const z = await import(obj.x = item); assert.sameValue(z.alt, 'read'); assert.sameValue(z.default, 7); } asyncTest(readOnce);"⟩,
  ⟨"./book.js",dependency⟩]

theorem sloppy : Pass false restricted := sound (by kernel_rfl)

theorem strict_denied : check true restricted = false := by kernel_rfl

private def probe (expr : String) : List Modules.File := [
  ⟨"./main.js","const b = './book.js'; async function readOnce() { const z = await import(" ++ expr ++ "); assert.sameValue(z.alt, 'read'); assert.sameValue(z.default, 7); } asyncTest(readOnce);"⟩,
  ⟨"./book.js",dependency⟩]

theorem nested_wait : ∀ strict, Pass strict (probe "await b") := both (by kernel_rfl)

theorem skipped : ∀ strict, Pass strict (probe "true ? b : missing") := both (by kernel_rfl)

theorem unbound : check false (probe "false ? b : missing") = false := by kernel_rfl

theorem extra_argument : check false (probe "b, {}") = false := by kernel_rfl

theorem wrong_namespace : check false
    [⟨"./main.js",source⟩,⟨"./book.js","export var alt = 'other'; export default 7;"⟩] = false :=
  by kernel_rfl

theorem wrong_name : check false
    [⟨"./main.js",source⟩,⟨"./else.js","export var alt = 'read'; export default 7;"⟩] = false :=
  by kernel_rfl

theorem then_export : check false
    [⟨"./main.js",source⟩,⟨"./book.js",dependency ++ "export var then = 0;"⟩] = false :=
  by kernel_rfl

theorem bad_target : check false
    [⟨"./main.js",source⟩,⟨"./book.js",dependency ++ "throw 0;"⟩] = false := by kernel_rfl

theorem shadow : check false
    [⟨"./main.js","const asyncTest = () => 'x'; " ++ source⟩,⟨"./book.js",dependency⟩] = false :=
  by kernel_rfl

theorem tail : check false
    [⟨"./main.js",source ++ " $DONE();"⟩,⟨"./book.js",dependency⟩] = false :=
  by kernel_rfl

theorem extra_module : check false (files ++ [⟨"./extra.js",""⟩]) = false := by kernel_rfl

theorem pending : Report.clean ⟨beginRun.pool,[returned]⟩ = false := by kernel_rfl

theorem no_fallback : check true (probe "({})") = false := by kernel_rfl

end JsProof.Test262.DynamicArgument.Tests

#print axioms JsProof.Test262.DynamicArgument.Namespace
#print axioms JsProof.Test262.DynamicArgument.guard_ok
#print axioms JsProof.Test262.DynamicArgument.passive
#print axioms JsProof.Test262.DynamicArgument.Namespace.db
#print axioms JsProof.Test262.DynamicArgument.Namespace.read
#print axioms JsProof.Test262.DynamicArgument.host
#print axioms JsProof.Test262.DynamicArgument.load
#print axioms JsProof.Test262.DynamicArgument.Loaded
#print axioms JsProof.Test262.DynamicArgument.loaded
#print axioms JsProof.Test262.DynamicArgument.Claim
#print axioms JsProof.Test262.DynamicArgument.Claim.agrees
#print axioms JsProof.Test262.DynamicArgument.Claim.observed
#print axioms JsProof.Test262.DynamicArgument.Ref
#print axioms JsProof.Test262.DynamicArgument.Prototype
#print axioms JsProof.Test262.DynamicArgument.Override
#print axioms JsProof.Test262.DynamicArgument.Value
#print axioms JsProof.Test262.DynamicArgument.Intro
#print axioms JsProof.Test262.DynamicArgument.Place
#print axioms JsProof.Test262.DynamicArgument.Field
#print axioms JsProof.Test262.DynamicArgument.Test
#print axioms JsProof.Test262.DynamicArgument.Expr
#print axioms JsProof.Test262.DynamicArgument.Resume
#print axioms JsProof.Test262.DynamicArgument.Query
#print axioms JsProof.Test262.DynamicArgument.Segment
#print axioms JsProof.Test262.DynamicArgument.Program
#print axioms JsProof.Test262.DynamicArgument.Cell
#print axioms JsProof.Test262.DynamicArgument.State
#print axioms JsProof.Test262.DynamicArgument.selectCell
#print axioms JsProof.Test262.DynamicArgument.State.find
#print axioms JsProof.Test262.DynamicArgument.State.rebind
#print axioms JsProof.Test262.DynamicArgument.State.here
#print axioms JsProof.Test262.DynamicArgument.State.elsewhere
#print axioms JsProof.Test262.DynamicArgument.name
#print axioms JsProof.Test262.DynamicArgument.Intro.bound
#print axioms JsProof.Test262.DynamicArgument.Query.bound
#print axioms JsProof.Test262.DynamicArgument.Program.bound
#print axioms JsProof.Test262.DynamicArgument.Program.closed
#print axioms JsProof.Test262.DynamicArgument.patch
#print axioms JsProof.Test262.DynamicArgument.State.deref
#print axioms JsProof.Test262.DynamicArgument.State.text
#print axioms JsProof.Test262.DynamicArgument.key
#print axioms JsProof.Test262.DynamicArgument.data
#print axioms JsProof.Test262.DynamicArgument.ordinary
#print axioms JsProof.Test262.DynamicArgument.noGetter
#print axioms JsProof.Test262.DynamicArgument.isolated
#print axioms JsProof.Test262.DynamicArgument.State.introOne
#print axioms JsProof.Test262.DynamicArgument.initial
#print axioms JsProof.Test262.DynamicArgument.freeze_step
#print axioms JsProof.Test262.DynamicArgument.readData
#print axioms JsProof.Test262.DynamicArgument.assignData
#print axioms JsProof.Test262.DynamicArgument.assigned
#print axioms JsProof.Test262.DynamicArgument.frozen
#print axioms JsProof.Test262.DynamicArgument.Place.before
#print axioms JsProof.Test262.DynamicArgument.Place.write
#print axioms JsProof.Test262.DynamicArgument.Place.evaluate
#print axioms JsProof.Test262.DynamicArgument.updated
#print axioms JsProof.Test262.DynamicArgument.appended
#print axioms JsProof.Test262.DynamicArgument.Operand
#print axioms JsProof.Test262.DynamicArgument.replacement
#print axioms JsProof.Test262.DynamicArgument.inherited
#print axioms JsProof.Test262.DynamicArgument.ownMethod
#print axioms JsProof.Test262.DynamicArgument.arrayData
#print axioms JsProof.Test262.DynamicArgument.receiver
#print axioms JsProof.Test262.DynamicArgument.prototypeOf
#print axioms JsProof.Test262.DynamicArgument.projection
#print axioms JsProof.Test262.DynamicArgument.primitive
#print axioms JsProof.Test262.DynamicArgument.read
#print axioms JsProof.Test262.DynamicArgument.singletonJoin
#print axioms JsProof.Test262.DynamicArgument.call
#print axioms JsProof.Test262.DynamicArgument.ops
#print axioms JsProof.Test262.DynamicArgument.toSpecifier
#print axioms JsProof.Test262.DynamicArgument.converted
#print axioms JsProof.Test262.DynamicArgument.text_specifier
#print axioms JsProof.Test262.DynamicArgument.own_wins
#print axioms JsProof.Test262.DynamicArgument.joined
#print axioms JsProof.Test262.DynamicArgument.default_array
#print axioms JsProof.Test262.DynamicArgument.sequence
#print axioms JsProof.Test262.DynamicArgument.sequence_last
#print axioms JsProof.Test262.DynamicArgument.invoke
#print axioms JsProof.Test262.DynamicArgument.selectText
#print axioms JsProof.Test262.DynamicArgument.removeValue
#print axioms JsProof.Test262.DynamicArgument.removed
#print axioms JsProof.Test262.DynamicArgument.Test.eval
#print axioms JsProof.Test262.DynamicArgument.logical
#print axioms JsProof.Test262.DynamicArgument.short_left
#print axioms JsProof.Test262.DynamicArgument.short_right
#print axioms JsProof.Test262.DynamicArgument.choose
#print axioms JsProof.Test262.DynamicArgument.selected
#print axioms JsProof.Test262.DynamicArgument.Expr.eval
#print axioms JsProof.Test262.DynamicArgument.assigned_argument
#print axioms JsProof.Test262.DynamicArgument.Pending
#print axioms JsProof.Test262.DynamicArgument.Frame
#print axioms JsProof.Test262.DynamicArgument.Result
#print axioms JsProof.Test262.DynamicArgument.sentValue
#print axioms JsProof.Test262.DynamicArgument.next
#print axioms JsProof.Test262.DynamicArgument.suspend_then_request
#print axioms JsProof.Test262.DynamicArgument.checkedYield
#print axioms JsProof.Test262.DynamicArgument.Resume.run
#print axioms JsProof.Test262.DynamicArgument.Query.prepare
#print axioms JsProof.Test262.DynamicArgument.resumed
#print axioms JsProof.Test262.DynamicArgument.post_store
#print axioms JsProof.Test262.DynamicArgument.inner_wait
#print axioms JsProof.Test262.DynamicArgument.Reaction
#print axioms JsProof.Test262.DynamicArgument.Pool
#print axioms JsProof.Test262.DynamicArgument.Machine
#print axioms JsProof.Test262.DynamicArgument.beginRun
#print axioms JsProof.Test262.DynamicArgument.attach
#print axioms JsProof.Test262.DynamicArgument.retain_observer
#print axioms JsProof.Test262.DynamicArgument.pop
#print axioms JsProof.Test262.DynamicArgument.popped
#print axioms JsProof.Test262.DynamicArgument.textResult
#print axioms JsProof.Test262.DynamicArgument.textJobs
#print axioms JsProof.Test262.DynamicArgument.text_queued
#print axioms JsProof.Test262.DynamicArgument.operand
#print axioms JsProof.Test262.DynamicArgument.text_resumed
#print axioms JsProof.Test262.DynamicArgument.allocate
#print axioms JsProof.Test262.DynamicArgument.waitFor
#print axioms JsProof.Test262.DynamicArgument.wait_for_pending
#print axioms JsProof.Test262.DynamicArgument.namespaceResult
#print axioms JsProof.Test262.DynamicArgument.deliver
#print axioms JsProof.Test262.DynamicArgument.received
#print axioms JsProof.Test262.DynamicArgument.returned
#print axioms JsProof.Test262.DynamicArgument.Report
#print axioms JsProof.Test262.DynamicArgument.report
#print axioms JsProof.Test262.DynamicArgument.finish
#print axioms JsProof.Test262.DynamicArgument.Finished
#print axioms JsProof.Test262.DynamicArgument.finished
#print axioms JsProof.Test262.DynamicArgument.allFulfilled
#print axioms JsProof.Test262.DynamicArgument.allFulfilled_iff
#print axioms JsProof.Test262.DynamicArgument.Report.clean
#print axioms JsProof.Test262.DynamicArgument.Quiet
#print axioms JsProof.Test262.DynamicArgument.quiet
#print axioms JsProof.Test262.DynamicArgument.Context
#print axioms JsProof.Test262.DynamicArgument.paused
#print axioms JsProof.Test262.DynamicArgument.waiting
#print axioms JsProof.Test262.DynamicArgument.advance
#print axioms JsProof.Test262.DynamicArgument.Opening
#print axioms JsProof.Test262.DynamicArgument.Checked
#print axioms JsProof.Test262.DynamicArgument.advance_sound
#print axioms JsProof.Test262.DynamicArgument.Checked.delivery
#print axioms JsProof.Test262.DynamicArgument.Scan.template
#print axioms JsProof.Test262.DynamicArgument.Scan.part
#print axioms JsProof.Test262.DynamicArgument.Scan.scan
#print axioms JsProof.Test262.DynamicArgument.Scan.Scanned
#print axioms JsProof.Test262.DynamicArgument.Scan.scan_sound
#print axioms JsProof.Test262.DynamicArgument.Scan.Scanned.unique
#print axioms JsProof.Test262.DynamicArgument.Scan.tokenize
#print axioms JsProof.Test262.DynamicArgument.Scan.tokenized
#print axioms JsProof.Test262.DynamicArgument.Scan.same_tokens
#print axioms JsProof.Test262.DynamicArgument.Read.Reader
#print axioms JsProof.Test262.DynamicArgument.Read.legal
#print axioms JsProof.Test262.DynamicArgument.Read.ident
#print axioms JsProof.Test262.DynamicArgument.Read.ref
#print axioms JsProof.Test262.DynamicArgument.Read.field
#print axioms JsProof.Test262.DynamicArgument.Read.fields
#print axioms JsProof.Test262.DynamicArgument.Read.record
#print axioms JsProof.Test262.DynamicArgument.Read.product
#print axioms JsProof.Test262.DynamicArgument.Read.arrow
#print axioms JsProof.Test262.DynamicArgument.Read.init
#print axioms JsProof.Test262.DynamicArgument.Read.declaration
#print axioms JsProof.Test262.DynamicArgument.Read.overrideOf
#print axioms JsProof.Test262.DynamicArgument.Read.freeze
#print axioms JsProof.Test262.DynamicArgument.Read.generator
#print axioms JsProof.Test262.DynamicArgument.Read.tag
#print axioms JsProof.Test262.DynamicArgument.Read.constructor
#print axioms JsProof.Test262.DynamicArgument.Read.helper
#print axioms JsProof.Test262.DynamicArgument.Read.introOne
#print axioms JsProof.Test262.DynamicArgument.Read.prelude
#print axioms JsProof.Test262.DynamicArgument.Read.group
#print axioms JsProof.Test262.DynamicArgument.Read.subscript
#print axioms JsProof.Test262.DynamicArgument.Read.path
#print axioms JsProof.Test262.DynamicArgument.Read.test
#print axioms JsProof.Test262.DynamicArgument.Read.conditional
#print axioms JsProof.Test262.DynamicArgument.Read.store
#print axioms JsProof.Test262.DynamicArgument.Read.postfixExpr
#print axioms JsProof.Test262.DynamicArgument.Read.literalExpr
#print axioms JsProof.Test262.DynamicArgument.Read.expression
#print axioms JsProof.Test262.DynamicArgument.Read.Start
#print axioms JsProof.Test262.DynamicArgument.Read.firstStep
#print axioms JsProof.Test262.DynamicArgument.Read.start
#print axioms JsProof.Test262.DynamicArgument.Read.query
#print axioms JsProof.Test262.DynamicArgument.Read.awaited
#print axioms JsProof.Test262.DynamicArgument.Read.claim
#print axioms JsProof.Test262.DynamicArgument.Read.segment
#print axioms JsProof.Test262.DynamicArgument.Read.segments
#print axioms JsProof.Test262.DynamicArgument.Read.whole
#print axioms JsProof.Test262.DynamicArgument.Read.program
#print axioms JsProof.Test262.DynamicArgument.Read.decode
#print axioms JsProof.Test262.DynamicArgument.Read.Parsed
#print axioms JsProof.Test262.DynamicArgument.Read.parsed
#print axioms JsProof.Test262.DynamicArgument.execute
#print axioms JsProof.Test262.DynamicArgument.Executes
#print axioms JsProof.Test262.DynamicArgument.executes_iff
#print axioms JsProof.Test262.DynamicArgument.Executes.deterministic
#print axioms JsProof.Test262.DynamicArgument.Executes.count
#print axioms JsProof.Test262.DynamicArgument.item
#print axioms JsProof.Test262.DynamicArgument.Executes.at_index
#print axioms JsProof.Test262.DynamicArgument.Executes.first
#print axioms JsProof.Test262.DynamicArgument.replay
#print axioms JsProof.Test262.DynamicArgument.check
#print axioms JsProof.Test262.DynamicArgument.Completed
#print axioms JsProof.Test262.DynamicArgument.Pass
#print axioms JsProof.Test262.DynamicArgument.sound
#print axioms JsProof.Test262.DynamicArgument.bothModes
#print axioms JsProof.Test262.DynamicArgument.both
#print axioms JsProof.Test262.DynamicArgument.Completed.observations
#print axioms JsProof.Test262.DynamicArgument.Tests.valid
#print axioms JsProof.Test262.DynamicArgument.Tests.sloppy
#print axioms JsProof.Test262.DynamicArgument.Tests.strict_denied
#print axioms JsProof.Test262.DynamicArgument.Tests.nested_wait
#print axioms JsProof.Test262.DynamicArgument.Tests.skipped
#print axioms JsProof.Test262.DynamicArgument.Tests.unbound
#print axioms JsProof.Test262.DynamicArgument.Tests.extra_argument
#print axioms JsProof.Test262.DynamicArgument.Tests.wrong_namespace
#print axioms JsProof.Test262.DynamicArgument.Tests.wrong_name
#print axioms JsProof.Test262.DynamicArgument.Tests.then_export
#print axioms JsProof.Test262.DynamicArgument.Tests.bad_target
#print axioms JsProof.Test262.DynamicArgument.Tests.shadow
#print axioms JsProof.Test262.DynamicArgument.Tests.tail
#print axioms JsProof.Test262.DynamicArgument.Tests.extra_module
#print axioms JsProof.Test262.DynamicArgument.Tests.pending
#print axioms JsProof.Test262.DynamicArgument.Tests.no_fallback
