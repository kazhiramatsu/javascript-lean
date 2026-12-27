import Test262Reflexivity
import Test262DynamicOptionFault
import Test262DynamicOptionAbrupt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Tests
private def opening := "function verify(q, why) {return q.then(function(){throw new Test262Error('unexpected ' + why + '!');},function(ex){assert.sameValue(ex.constructor,TypeError,why);});} Promise.all(["
private def ending := "]).then(function(){}).then($DONE,$DONE);"
private def invalid := "verify(import('book', {with:{'abc': 8n}}), 'bad value')"
private def groups := opening ++ invalid ++ ",verify(import('first', null), 'none')" ++ ending

theorem aggregate : ∀ strict, Fault.Pass strict groups := Fault.sound (by kernel_rfl)

private def sync := "var b=0; var c=0; var g = function*(){b+=1,import('book',yield),c+=1;}();g.next(); var out=g.return(9);assert.sameValue(out.done,true);assert.sameValue(out.value,9);assert.sameValue(b,1);assert.sameValue(c,0);"
theorem suspended : ∀ strict, Abrupt.Pass strict sync := Abrupt.sound (by kernel_rfl)

private def one := "var token = new Test262Error(); var opts = { get with() {throw token;} }; import('x',opts).then(function(){throw new Test262Error('unexpected');},function(err){assert.sameValue(err,token);}).then($DONE,$DONE);"

theorem captured_one : ∀ strict, Fault.Pass strict one := Fault.sound (by kernel_rfl)

theorem swallowed : Fault.check (one ++ "$DONE();") = false := by kernel_rfl

theorem valid_option_rejected_by_reader : Fault.check
    (opening ++ "verify(import('x', {with:undefined}), 'valid')" ++ ending) = false :=
  by kernel_rfl

theorem syntax_gap : Fault.check
    (opening ++ "verify(import('x', 8 n), 'bad')" ++ ending) = false := by kernel_rfl

theorem leading_zero : Fault.check
    (opening ++ "verify(import('x', 08n), 'bad')" ++ ending) = false := by kernel_rfl

theorem no_calls : Fault.check (opening ++ ending) = false := by kernel_rfl

theorem untouched : Abrupt.check (sync ++ "b += 1;") = false := by kernel_rfl

theorem bad_counters : Abrupt.check
    "var b=0; var c=0; var g = function*(){b+=1,import('book',yield),c+=1;}();g.next(); var out=g.return(9);assert.sameValue(out.done,true);assert.sameValue(out.value,9);assert.sameValue(b,1);assert.sameValue(c,1);" = false := by kernel_rfl

theorem bad_return : Abrupt.check
    "var b=0; var c=0; var g = function*(){b+=1,import('book',yield),c+=1;}();g.next(); var out=g.return(9);assert.sameValue(out.done,true);assert.sameValue(out.value,8);assert.sameValue(b,1);assert.sameValue(c,0);" = false := by kernel_rfl

theorem identity_shadow : Fault.check
    "var token = new Test262Error(); var opts = { get with() {throw token;} }; import('x',opts).then(function(){throw new Test262Error('unexpected');},function(token){assert.sameValue(err,token);}).then($DONE,$DONE);" = false := by kernel_rfl

theorem before_getter :
    Call.evaluate ⟨.throwing,.withGetter⟩ = some (.reject .original,[.toString]) :=
  conversion_first _

theorem value_getter :
    Call.evaluate ⟨.text [],.entryGetter []⟩ = some (.reject .original,[.valueGetter]) :=
  by kernel_rfl

theorem missing_watch : Fault.settled (({} : AsyncGeneratorBrand.Tasks).alloc) 1 = false :=
  by kernel_rfl

end JsProof.Test262.DynamicOption.Tests

#print axioms JsProof.Test262.DynamicOption.Specifier
#print axioms JsProof.Test262.DynamicOption.Literal
#print axioms JsProof.Test262.DynamicOption.Trap
#print axioms JsProof.Test262.DynamicOption.Options
#print axioms JsProof.Test262.DynamicOption.Call
#print axioms JsProof.Test262.DynamicOption.Event
#print axioms JsProof.Test262.DynamicOption.Log
#print axioms JsProof.Test262.DynamicOption.Heap
#print axioms JsProof.Test262.DynamicOption.ascii
#print axioms JsProof.Test262.DynamicOption.withKey
#print axioms JsProof.Test262.DynamicOption.typeKey
#print axioms JsProof.Test262.DynamicOption.hiddenKey
#print axioms JsProof.Test262.DynamicOption.absentKey
#print axioms JsProof.Test262.DynamicOption.json
#print axioms JsProof.Test262.DynamicOption.thrown
#print axioms JsProof.Test262.DynamicOption.Literal.eval
#print axioms JsProof.Test262.DynamicOption.Specifier.eval
#print axioms JsProof.Test262.DynamicOption.Options.eval
#print axioms JsProof.Test262.DynamicOption.Options.outer
#print axioms JsProof.Test262.DynamicOption.Options.inner
#print axioms JsProof.Test262.DynamicOption.realm
#print axioms JsProof.Test262.DynamicOption.note
#print axioms JsProof.Test262.DynamicOption.getter
#print axioms JsProof.Test262.DynamicOption.read
#print axioms JsProof.Test262.DynamicOption.methods
#print axioms JsProof.Test262.DynamicOption.convert
#print axioms JsProof.Test262.DynamicOption.captured
#print axioms JsProof.Test262.DynamicOption.getter_identity
#print axioms JsProof.Test262.DynamicOption.entry_identity
#print axioms JsProof.Test262.DynamicOption.Trap.keys
#print axioms JsProof.Test262.DynamicOption.Trap.own
#print axioms JsProof.Test262.DynamicOption.Trap.read
#print axioms JsProof.Test262.DynamicOption.Trap.hooks
#print axioms JsProof.Test262.DynamicOption.hooks
#print axioms JsProof.Test262.DynamicOption.factory
#print axioms JsProof.Test262.DynamicOption.ops
#print axioms JsProof.Test262.DynamicOption.entries
#print axioms JsProof.Test262.DynamicOption.enumerated
#print axioms JsProof.Test262.DynamicOption.trap_throw
#print axioms JsProof.Test262.DynamicOption.indexed
#print axioms JsProof.Test262.DynamicOption.length
#print axioms JsProof.Test262.DynamicOption.Entry
#print axioms JsProof.Test262.DynamicOption.unpack
#print axioms JsProof.Test262.DynamicOption.Reason
#print axioms JsProof.Test262.DynamicOption.Action
#print axioms JsProof.Test262.DynamicOption.Outcome
#print axioms JsProof.Test262.DynamicOption.refused
#print axioms JsProof.Test262.DynamicOption.attributes
#print axioms JsProof.Test262.DynamicOption.finishEntries
#print axioms JsProof.Test262.DynamicOption.afterGet
#print axioms JsProof.Test262.DynamicOption.options
#print axioms JsProof.Test262.DynamicOption.dispatch
#print axioms JsProof.Test262.DynamicOption.Call.evaluate
#print axioms JsProof.Test262.DynamicOption.Applied
#print axioms JsProof.Test262.DynamicOption.evaluated
#print axioms JsProof.Test262.DynamicOption.Applied.unique
#print axioms JsProof.Test262.DynamicOption.options_get
#print axioms JsProof.Test262.DynamicOption.with_object
#print axioms JsProof.Test262.DynamicOption.conversion_first
#print axioms JsProof.Test262.DynamicOption.with_raised
#print axioms JsProof.Test262.DynamicOption.ownkeys_raised
#print axioms JsProof.Test262.DynamicOption.data_wrong
#print axioms JsProof.Test262.DynamicOption.Interrupt.Exit
#print axioms JsProof.Test262.DynamicOption.Interrupt.Store
#print axioms JsProof.Test262.DynamicOption.Interrupt.Result
#print axioms JsProof.Test262.DynamicOption.Interrupt.continueWith
#print axioms JsProof.Test262.DynamicOption.Interrupt.interrupted
#print axioms JsProof.Test262.DynamicOption.Interrupt.rejected
#print axioms JsProof.Test262.DynamicOption.Interrupt.sent
#print axioms JsProof.Test262.DynamicOption.Interrupt.sequenceTail
#print axioms JsProof.Test262.DynamicOption.Interrupt.begin
#print axioms JsProof.Test262.DynamicOption.Interrupt.Driver
#print axioms JsProof.Test262.DynamicOption.Interrupt.Step
#print axioms JsProof.Test262.DynamicOption.Interrupt.Driver.start
#print axioms JsProof.Test262.DynamicOption.Interrupt.Driver.resume
#print axioms JsProof.Test262.DynamicOption.Interrupt.Driver.exit
#print axioms JsProof.Test262.DynamicOption.Interrupt.Driver.run
#print axioms JsProof.Test262.DynamicOption.Interrupt.effect
#print axioms JsProof.Test262.DynamicOption.Interrupt.retained
#print axioms JsProof.Test262.DynamicOption.Interrupt.return_overrides
#print axioms JsProof.Test262.DynamicOption.Interrupt.throw_before_conversion
#print axioms JsProof.Test262.DynamicOption.Category
#print axioms JsProof.Test262.DynamicOption.Category.prototype
#print axioms JsProof.Test262.DynamicOption.Category.constructorId
#print axioms JsProof.Test262.DynamicOption.constructorKey
#print axioms JsProof.Test262.DynamicOption.prototype
#print axioms JsProof.Test262.DynamicOption.errorHeap
#print axioms JsProof.Test262.DynamicOption.constructor
#print axioms JsProof.Test262.DynamicOption.sameCtor
#print axioms JsProof.Test262.DynamicOption.constructor_read
#print axioms JsProof.Test262.DynamicOption.sameCtor_iff
#print axioms JsProof.Test262.DynamicOption.Abrupt.Subject
#print axioms JsProof.Test262.DynamicOption.Abrupt.intro
#print axioms JsProof.Test262.DynamicOption.Abrupt.same
#print axioms JsProof.Test262.DynamicOption.Abrupt.operand
#print axioms JsProof.Test262.DynamicOption.Abrupt.finish
#print axioms JsProof.Test262.DynamicOption.Abrupt.raises
#print axioms JsProof.Test262.DynamicOption.Abrupt.closes
#print axioms JsProof.Test262.DynamicOption.Abrupt.parse
#print axioms JsProof.Test262.DynamicOption.Abrupt.readSource
#print axioms JsProof.Test262.DynamicOption.Abrupt.decoded
#print axioms JsProof.Test262.DynamicOption.Abrupt.Subject.test
#print axioms JsProof.Test262.DynamicOption.Abrupt.Observed
#print axioms JsProof.Test262.DynamicOption.Abrupt.observed
#print axioms JsProof.Test262.DynamicOption.Abrupt.check
#print axioms JsProof.Test262.DynamicOption.Abrupt.Completed
#print axioms JsProof.Test262.DynamicOption.Abrupt.Pass
#print axioms JsProof.Test262.DynamicOption.Abrupt.sound
#print axioms JsProof.Test262.DynamicOption.Abrupt.Completed.no_dispatch
#print axioms JsProof.Test262.DynamicOption.Fault.Probe
#print axioms JsProof.Test262.DynamicOption.Fault.Program
#print axioms JsProof.Test262.DynamicOption.Fault.Program.probe
#print axioms JsProof.Test262.DynamicOption.Fault.Program.calls
#print axioms JsProof.Test262.DynamicOption.Fault.rejection
#print axioms JsProof.Test262.DynamicOption.Fault.Probe.expected
#print axioms JsProof.Test262.DynamicOption.Fault.probe
#print axioms JsProof.Test262.DynamicOption.Fault.probe_correct
#print axioms JsProof.Test262.DynamicOption.Fault.Failure
#print axioms JsProof.Test262.DynamicOption.Fault.rejectedCall
#print axioms JsProof.Test262.DynamicOption.Fault.collectFailures
#print axioms JsProof.Test262.DynamicOption.Fault.Issues
#print axioms JsProof.Test262.DynamicOption.Fault.issued
#print axioms JsProof.Test262.DynamicOption.Fault.Issued
#print axioms JsProof.Test262.DynamicOption.Fault.all_issued
#print axioms JsProof.Test262.DynamicOption.Fault.launch
#print axioms JsProof.Test262.DynamicOption.Fault.collect
#print axioms JsProof.Test262.DynamicOption.Fault.Program.suffix
#print axioms JsProof.Test262.DynamicOption.Fault.Program.commands
#print axioms JsProof.Test262.DynamicOption.Fault.Program.dispatched
#print axioms JsProof.Test262.DynamicOption.Fault.State
#print axioms JsProof.Test262.DynamicOption.Fault.World
#print axioms JsProof.Test262.DynamicOption.Fault.Program.observe
#print axioms JsProof.Test262.DynamicOption.Fault.Program.react
#print axioms JsProof.Test262.DynamicOption.Fault.Program.next
#print axioms JsProof.Test262.DynamicOption.Fault.inspections
#print axioms JsProof.Test262.DynamicOption.Fault.collected
#print axioms JsProof.Test262.DynamicOption.Fault.values
#print axioms JsProof.Test262.DynamicOption.Fault.Program.jobs
#print axioms JsProof.Test262.DynamicOption.Fault.Program.entries
#print axioms JsProof.Test262.DynamicOption.Fault.Program.accept
#print axioms JsProof.Test262.DynamicOption.Fault.Program.first
#print axioms JsProof.Test262.DynamicOption.Fault.Program.driver
#print axioms JsProof.Test262.DynamicOption.Fault.Program.checked_error
#print axioms JsProof.Test262.DynamicOption.Fault.Program.origin
#print axioms JsProof.Test262.DynamicOption.Fault.history
#print axioms JsProof.Test262.DynamicOption.Fault.Completed
#print axioms JsProof.Test262.DynamicOption.Fault.completed
#print axioms JsProof.Test262.DynamicOption.Fault.Program.check
#print axioms JsProof.Test262.DynamicOption.Fault.Program.check_iff
#print axioms JsProof.Test262.DynamicOption.Fault.Completed.minimum
#print axioms JsProof.Test262.DynamicOption.Fault.Issued.at_input
#print axioms JsProof.Test262.DynamicOption.Fault.inspection_at
#print axioms JsProof.Test262.DynamicOption.Fault.Completed.at_input
#print axioms JsProof.Test262.DynamicOption.Fault.settled
#print axioms JsProof.Test262.DynamicOption.Fault.settled_iff
#print axioms JsProof.Test262.DynamicOption.Fault.Accounted
#print axioms JsProof.Test262.DynamicOption.Fault.Program.allDone
#print axioms JsProof.Test262.DynamicOption.Fault.Program.allDone_iff
#print axioms JsProof.Test262.DynamicOption.Scan.numeral
#print axioms JsProof.Test262.DynamicOption.Scan.big
#print axioms JsProof.Test262.DynamicOption.Scan.part
#print axioms JsProof.Test262.DynamicOption.Scan.scan
#print axioms JsProof.Test262.DynamicOption.Scan.Scanned
#print axioms JsProof.Test262.DynamicOption.Scan.scan_sound
#print axioms JsProof.Test262.DynamicOption.Scan.tokenize
#print axioms JsProof.Test262.DynamicOption.Scan.scanned
#print axioms JsProof.Test262.DynamicOption.Scan.same
#print axioms JsProof.Test262.DynamicOption.Fault.Read.Reader
#print axioms JsProof.Test262.DynamicOption.Fault.Read.throwing
#print axioms JsProof.Test262.DynamicOption.Fault.Read.throwsSpecifier
#print axioms JsProof.Test262.DynamicOption.Fault.Read.getter
#print axioms JsProof.Test262.DynamicOption.Fault.Read.ownKeys
#print axioms JsProof.Test262.DynamicOption.Fault.Read.throwsField
#print axioms JsProof.Test262.DynamicOption.Fault.Read.throwsEntry
#print axioms JsProof.Test262.DynamicOption.Fault.Read.secondThen
#print axioms JsProof.Test262.DynamicOption.Fault.Read.compareIdentity
#print axioms JsProof.Test262.DynamicOption.Fault.Read.single
#print axioms JsProof.Test262.DynamicOption.Fault.Read.literal
#print axioms JsProof.Test262.DynamicOption.Fault.Read.options
#print axioms JsProof.Test262.DynamicOption.Fault.Read.helper
#print axioms JsProof.Test262.DynamicOption.Fault.Read.testAt
#print axioms JsProof.Test262.DynamicOption.Fault.Read.more
#print axioms JsProof.Test262.DynamicOption.Fault.Read.batch
#print axioms JsProof.Test262.DynamicOption.Fault.Read.parse
#print axioms JsProof.Test262.DynamicOption.Fault.Read.source
#print axioms JsProof.Test262.DynamicOption.Fault.Read.parsed
#print axioms JsProof.Test262.DynamicOption.Fault.check
#print axioms JsProof.Test262.DynamicOption.Fault.Pass
#print axioms JsProof.Test262.DynamicOption.Fault.check_iff
#print axioms JsProof.Test262.DynamicOption.Fault.sound
#print axioms JsProof.Test262.DynamicOption.Fault.Pass.no_host
#print axioms JsProof.Test262.DynamicOption.Tests.aggregate
#print axioms JsProof.Test262.DynamicOption.Tests.suspended
#print axioms JsProof.Test262.DynamicOption.Tests.captured_one
#print axioms JsProof.Test262.DynamicOption.Tests.swallowed
#print axioms JsProof.Test262.DynamicOption.Tests.valid_option_rejected_by_reader
#print axioms JsProof.Test262.DynamicOption.Tests.syntax_gap
#print axioms JsProof.Test262.DynamicOption.Tests.leading_zero
#print axioms JsProof.Test262.DynamicOption.Tests.no_calls
#print axioms JsProof.Test262.DynamicOption.Tests.untouched
#print axioms JsProof.Test262.DynamicOption.Tests.bad_counters
#print axioms JsProof.Test262.DynamicOption.Tests.bad_return
#print axioms JsProof.Test262.DynamicOption.Tests.identity_shadow
#print axioms JsProof.Test262.DynamicOption.Tests.before_getter
#print axioms JsProof.Test262.DynamicOption.Tests.value_getter
#print axioms JsProof.Test262.DynamicOption.Tests.missing_watch
