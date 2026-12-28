import Test262ChainAwait
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainAwait.Tests

def accepts (helper : Bool) (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse helper ts with
    | some p => check p
    | none => false
  | .error _ => false

def receiver (lhs : String) :=
  "async function thisFn(){return await this?.a}thisFn.call({a:Promise.resolve(9)})" ++
  ".then(function(arg){assert.sameValue(" ++ lhs ++ ",arg);}).then($DONE,$DONE);"

def wrapped (body : String) :=
  "async function checkAssertions(){" ++ body ++ "}asyncTest(checkAssertions);"

def nested := wrapped (
  "assert.sameValue(await {a:[2]}?.a[0],2);const b={c:[7,8]};" ++
  "assert.sameValue(b?.c[await Promise.resolve(0)],7);" ++
  "function e(val){return val;}" ++
  "assert.sameValue({d:e}?.d(await Promise.resolve([9,10]))[0],9);" ++
  "assert.sameValue(undefined?.arr[await Promise.reject(new Error('dead'))],undefined);")

theorem saved_receiver : accepts true nested = true := by kernel_rfl

theorem wrong_answer : accepts false (receiver "8") = false := by kernel_rfl

theorem exact_return : accepts false (receiver "9") = true := by kernel_rfl

theorem wrong_harness : accepts true (receiver "9") = false := by kernel_rfl

theorem missing_helper : accepts false nested = false := by kernel_rfl

def simple := wrapped (
  "assert.sameValue(await 'bc'?.[1],'c');assert.sameValue(await null?.a,undefined);")

theorem string_read : accepts true simple = true := by kernel_rfl

theorem trailing : accepts true (simple ++ "Promise.reject(7);") = false := by kernel_rfl

theorem newline : accepts false (
    "async function thisFn(){return\nawait this?.a}thisFn.call({a:Promise.resolve(9)})" ++
    ".then(function(arg){assert.sameValue(9,arg);}).then($DONE,$DONE);") = false := by kernel_rfl

def direct (sep endValue : String) := wrapped (
  "assert.sameValue(await [1]?.[0],1);assert.sameValue([7,8]?.[await Promise.resolve(0)],7);" ++
  "assert.sameValue([9,await Promise.resolve(10)]?.[1],10);assert.sameValue(undefined" ++ sep ++
  "[await Promise.reject(new Error('dead'))]," ++ endValue ++ ");")

theorem slot_appended : accepts true (direct "?." "undefined") = true := by kernel_rfl

theorem no_skip : accepts true (direct "" "undefined") = false := by kernel_rfl

theorem wrong_skip : accepts true (direct "?." "0") = false := by kernel_rfl

theorem late_reject (d : Data) :
    react 3 d (.report true,.rejected Async.undef) =
      some ({d with reports := d.reports ++ [[Async.undef]],failed := d.failed || true},
        [.settle 3 Async.unitResult]) := by rfl


end JsProof.Test262.ChainAwait.Tests

#print axioms JsProof.Test262.ChainAwait.Saved
#print axioms JsProof.Test262.ChainAwait.prepare
#print axioms JsProof.Test262.ChainAwait.resume
#print axioms JsProof.Test262.ChainAwait.prepared
#print axioms JsProof.Test262.ChainAwait.resume_same
#print axioms JsProof.Test262.ChainAwait.retains
#print axioms JsProof.Test262.ChainAwait.key_after
#print axioms JsProof.Test262.ChainAwait.poison_skipped
#print axioms JsProof.Test262.ChainAwait.Memory
#print axioms JsProof.Test262.ChainAwait.Store
#print axioms JsProof.Test262.ChainAwait.initial
#print axioms JsProof.Test262.ChainAwait.array
#print axioms JsProof.Test262.ChainAwait.object
#print axioms JsProof.Test262.ChainAwait.box
#print axioms JsProof.Test262.ChainAwait.read
#print axioms JsProof.Test262.ChainAwait.read_unit
#print axioms JsProof.Test262.ChainAwait.invoke
#print axioms JsProof.Test262.ChainAwait.ops
#print axioms JsProof.Test262.ChainAwait.second
#print axioms JsProof.Test262.ChainAwait.installed
#print axioms JsProof.Test262.ChainAwait.encode
#print axioms JsProof.Test262.ChainAwait.decode
#print axioms JsProof.Test262.ChainAwait.no_adoption
#print axioms JsProof.Test262.ChainAwait.Site
#print axioms JsProof.Test262.ChainAwait.Continue
#print axioms JsProof.Test262.ChainAwait.Pause
#print axioms JsProof.Test262.ChainAwait.lifted
#print axioms JsProof.Test262.ChainAwait.fieldRef
#print axioms JsProof.Test262.ChainAwait.beginExpr
#print axioms JsProof.Test262.ChainAwait.finishExpr
#print axioms JsProof.Test262.ChainAwait.appendCall
#print axioms JsProof.Test262.ChainAwait.called
#print axioms JsProof.Test262.ChainAwait.Index
#print axioms JsProof.Test262.ChainAwait.unvisited
#print axioms JsProof.Test262.ChainAwait.dead
#print axioms JsProof.Test262.ChainAwait.dead_unchanged
#print axioms JsProof.Test262.ChainAwait.native
#print axioms JsProof.Test262.ChainAwait.fromThis
#print axioms JsProof.Test262.ChainAwait.read_fromThis
#print axioms JsProof.Test262.ChainAwait.Probe
#print axioms JsProof.Test262.ChainAwait.Skipped
#print axioms JsProof.Test262.ChainAwait.Checks
#print axioms JsProof.Test262.ChainAwait.Program
#print axioms JsProof.Test262.ChainAwait.Tag
#print axioms JsProof.Test262.ChainAwait.Phase
#print axioms JsProof.Test262.ChainAwait.mark
#print axioms JsProof.Test262.ChainAwait.Data
#print axioms JsProof.Test262.ChainAwait.State
#print axioms JsProof.Test262.ChainAwait.Task
#print axioms JsProof.Test262.ChainAwait.block
#print axioms JsProof.Test262.ChainAwait.start
#print axioms JsProof.Test262.ChainAwait.mismatch
#print axioms JsProof.Test262.ChainAwait.note
#print axioms JsProof.Test262.ChainAwait.close
#print axioms JsProof.Test262.ChainAwait.advance
#print axioms JsProof.Test262.ChainAwait.reported
#print axioms JsProof.Test262.ChainAwait.react
#print axioms JsProof.Test262.ChainAwait.Program.expected
#print axioms JsProof.Test262.ChainAwait.Program.phases
#print axioms JsProof.Test262.ChainAwait.Program.doneArgs
#print axioms JsProof.Test262.ChainAwait.Program.calls
#print axioms JsProof.Test262.ChainAwait.Program.post
#print axioms JsProof.Test262.ChainAwait.driver
#print axioms JsProof.Test262.ChainAwait.check
#print axioms JsProof.Test262.ChainAwait.closes
#print axioms JsProof.Test262.ChainAwait.resume_error
#print axioms JsProof.Test262.ChainAwait.return_start
#print axioms JsProof.Test262.ChainAwait.helper_start
#print axioms JsProof.Test262.ChainAwait.rejected_report
#print axioms JsProof.Test262.ChainAwait.path_eq
#print axioms JsProof.Test262.ChainAwait.trace
#print axioms JsProof.Test262.ChainAwait.exact_budget
#print axioms JsProof.Test262.ChainAwait.check_iff
#print axioms JsProof.Test262.ChainAwait.lex
#print axioms JsProof.Test262.ChainAwait.Read.caller
#print axioms JsProof.Test262.ChainAwait.Read.finish
#print axioms JsProof.Test262.ChainAwait.Read.pair
#print axioms JsProof.Test262.ChainAwait.Read.index
#print axioms JsProof.Test262.ChainAwait.Read.resolve
#print axioms JsProof.Test262.ChainAwait.Read.text
#print axioms JsProof.Test262.ChainAwait.Read.head
#print axioms JsProof.Test262.ChainAwait.Read.bound
#print axioms JsProof.Test262.ChainAwait.Read.direct
#print axioms JsProof.Test262.ChainAwait.Read.keyProbe
#print axioms JsProof.Test262.ChainAwait.Read.argument
#print axioms JsProof.Test262.ChainAwait.Read.slot
#print axioms JsProof.Test262.ChainAwait.Read.skipped
#print axioms JsProof.Test262.ChainAwait.Read.arrays
#print axioms JsProof.Test262.ChainAwait.Read.helper
#print axioms JsProof.Test262.ChainAwait.Read.receiver
#print axioms JsProof.Test262.ChainAwait.Read.script
#print axioms JsProof.Test262.ChainAwait.parse
#print axioms JsProof.Test262.ChainAwait.parse_iff
#print axioms JsProof.Test262.ChainAwait.Pass
#print axioms JsProof.Test262.ChainAwait.pass_both
#print axioms JsProof.Test262.ChainAwait.replay
#print axioms JsProof.Test262.ChainAwait.Pass.observations
#print axioms JsProof.Test262.ChainAwait.Tests.saved_receiver
#print axioms JsProof.Test262.ChainAwait.Tests.wrong_answer
#print axioms JsProof.Test262.ChainAwait.Tests.exact_return
#print axioms JsProof.Test262.ChainAwait.Tests.wrong_harness
#print axioms JsProof.Test262.ChainAwait.Tests.missing_helper
#print axioms JsProof.Test262.ChainAwait.Tests.string_read
#print axioms JsProof.Test262.ChainAwait.Tests.trailing
#print axioms JsProof.Test262.ChainAwait.Tests.newline
#print axioms JsProof.Test262.ChainAwait.Tests.slot_appended
#print axioms JsProof.Test262.ChainAwait.Tests.no_skip
#print axioms JsProof.Test262.ChainAwait.Tests.wrong_skip
#print axioms JsProof.Test262.ChainAwait.Tests.late_reject
