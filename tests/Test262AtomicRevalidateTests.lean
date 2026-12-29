import Test262AtomicRevalidate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicRevalidate.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p




def sample (method args : String) (field := "valueOf") (key := "makeIndex")
    (factory := "passthrough") (first := "nonClampedIntArrayConstructors") :=
  "testWithTypedArrayConstructors(function (TA) { testAtomicsIndexRevalidation(TA," ++
  " function (view, makeIndex) { Atomics." ++ method ++ "(view, {" ++ field ++ ":" ++
  key ++ "}" ++ args ++ "); }); }, " ++ first ++ ".concat(bigIntArrayConstructors),['" ++
  factory ++ "']);"

example : test (sample "store" ",'10'") = true := by kernel_rfl
example : test (sample "add" ",'10'") true = true := by kernel_rfl
example : test (sample "load" "") = true := by kernel_rfl
example : test (sample "compareExchange" ",'10','0'") = true := by kernel_rfl
example : test (sample "xor" ",'0'") = true := by kernel_rfl
example : test (sample "wait" ",'10'") = false := by kernel_rfl
example : test (sample "compareExchange" ",'0','10'") = false := by kernel_rfl
example : test (sample "add" ",'1'") = false := by kernel_rfl
example : test (sample "load" ",'0'") = false := by kernel_rfl
example : test (sample "store" ",10") = false := by kernel_rfl
example : test (sample "load" "" "toString") = false := by kernel_rfl
example : test (sample "load" "" "valueOf" "view") = false := by kernel_rfl
example : test (sample "load" "" "valueOf" "makeIndex" "immutable") = false := by kernel_rfl
example : test (sample "load" "" "valueOf" "makeIndex" "passthrough"
  "intArrayConstructors") = false := by kernel_rfl
example : test (sample "load" "" ++ "x();") = false := by kernel_rfl

example : gate .draft (Stage.fixed.view .int32) 12 15 = .error .typeError := by kernel_rfl
example : gate .draft (Stage.second.view .int32) 4 7 = .error .rangeError := by kernel_rfl
example : gate .published (Stage.second.view .int32) 4 7 = .proceed := by kernel_rfl
example : gate .draft (Stage.second.view .int32) 4 8 = .proceed := by kernel_rfl
example : gate .draft (Stage.first.view .bigUint64) 0 7 = .error .rangeError := by kernel_rfl
example : gate .draft (Stage.restoreAuto.view .bigUint64) 24 32 = .proceed := by kernel_rfl
example : (Program.mk .load []).trial .float32 = false := by kernel_rfl

def sampleAdd := Program.mk .add [GeneratorMeta.ascii "10"]

def afterAdd : Option Nat := do
  let step ← sampleAdd.operation .int32
  let serial ← AtomicCell.execute (TypedArrayResize.format .int32) (pair step) 0
  pure serial.final

example : afterAdd = some 20 := by kernel_rfl


end JsProof.Test262.AtomicRevalidate.Tests

#print axioms JsProof.Test262.AtomicRevalidate.Revision
#print axioms JsProof.Test262.AtomicRevalidate.Check
#print axioms JsProof.Test262.AtomicRevalidate.gate
#print axioms JsProof.Test262.AtomicRevalidate.last_inside
#print axioms JsProof.Test262.AtomicRevalidate.rejected
#print axioms JsProof.Test262.AtomicRevalidate.draft_iff
#print axioms JsProof.Test262.AtomicRevalidate.published_iff
#print axioms JsProof.Test262.AtomicRevalidate.missing_tail
#print axioms JsProof.Test262.AtomicRevalidate.unit_width
#print axioms JsProof.Test262.AtomicRevalidate.Stage
#print axioms JsProof.Test262.AtomicRevalidate.stages
#print axioms JsProof.Test262.AtomicRevalidate.Stage.isFixed
#print axioms JsProof.Test262.AtomicRevalidate.Stage.before
#print axioms JsProof.Test262.AtomicRevalidate.Stage.count
#print axioms JsProof.Test262.AtomicRevalidate.Stage.after
#print axioms JsProof.Test262.AtomicRevalidate.Stage.resizes
#print axioms JsProof.Test262.AtomicRevalidate.Stage.index
#print axioms JsProof.Test262.AtomicRevalidate.Stage.address
#print axioms JsProof.Test262.AtomicRevalidate.Stage.view
#print axioms JsProof.Test262.AtomicRevalidate.Stage.record
#print axioms JsProof.Test262.AtomicRevalidate.Stage.extent
#print axioms JsProof.Test262.AtomicRevalidate.Stage.resized
#print axioms JsProof.Test262.AtomicRevalidate.Stage.bounds
#print axioms JsProof.Test262.AtomicRevalidate.Stage.order
#print axioms JsProof.Test262.AtomicRevalidate.Effects
#print axioms JsProof.Test262.AtomicRevalidate.Stage.valueOf
#print axioms JsProof.Test262.AtomicRevalidate.Stage.callback
#print axioms JsProof.Test262.AtomicRevalidate.Stage.location
#print axioms JsProof.Test262.AtomicRevalidate.Stage.accessed
#print axioms JsProof.Test262.AtomicRevalidate.Stage.expected
#print axioms JsProof.Test262.AtomicRevalidate.Stage.outcome
#print axioms JsProof.Test262.AtomicRevalidate.Stage.disagrees
#print axioms JsProof.Test262.AtomicRevalidate.shrink
#print axioms JsProof.Test262.AtomicRevalidate.resized
#print axioms JsProof.Test262.AtomicRevalidate.prefix_preserved
#print axioms JsProof.Test262.AtomicRevalidate.shrunken
#print axioms JsProof.Test262.AtomicRevalidate.restored
#print axioms JsProof.Test262.AtomicRevalidate.restored_zero
#print axioms JsProof.Test262.AtomicRevalidate.restored_fresh
#print axioms JsProof.Test262.AtomicRevalidate.span
#print axioms JsProof.Test262.AtomicRevalidate.same_slot
#print axioms JsProof.Test262.AtomicRevalidate.clean_slot
#print axioms JsProof.Test262.AtomicRevalidate.Program
#print axioms JsProof.Test262.AtomicRevalidate.operands
#print axioms JsProof.Test262.AtomicRevalidate.Program.shape
#print axioms JsProof.Test262.AtomicRevalidate.scalar
#print axioms JsProof.Test262.AtomicRevalidate.payloads
#print axioms JsProof.Test262.AtomicRevalidate.convert
#print axioms JsProof.Test262.AtomicRevalidate.Program.operation
#print axioms JsProof.Test262.AtomicRevalidate.selected
#print axioms JsProof.Test262.AtomicRevalidate.Checkpoint
#print axioms JsProof.Test262.AtomicRevalidate.Program.probe
#print axioms JsProof.Test262.AtomicRevalidate.stage_check
#print axioms JsProof.Test262.AtomicRevalidate.stage_success
#print axioms JsProof.Test262.AtomicRevalidate.published_gap
#print axioms JsProof.Test262.AtomicRevalidate.constructors
#print axioms JsProof.Test262.AtomicRevalidate.Assertion
#print axioms JsProof.Test262.AtomicRevalidate.Stage.assertions
#print axioms JsProof.Test262.AtomicRevalidate.assertions
#print axioms JsProof.Test262.AtomicRevalidate.visits
#print axioms JsProof.Test262.AtomicRevalidate.roster
#print axioms JsProof.Test262.AtomicRevalidate.pair
#print axioms JsProof.Test262.AtomicRevalidate.Program.trial
#print axioms JsProof.Test262.AtomicRevalidate.Handles
#print axioms JsProof.Test262.AtomicRevalidate.trial_iff
#print axioms JsProof.Test262.AtomicRevalidate.Checked
#print axioms JsProof.Test262.AtomicRevalidate.Handles.checked
#print axioms JsProof.Test262.AtomicRevalidate.Checked.frame
#print axioms JsProof.Test262.AtomicRevalidate.run
#print axioms JsProof.Test262.AtomicRevalidate.Runs
#print axioms JsProof.Test262.AtomicRevalidate.run_iff
#print axioms JsProof.Test262.AtomicRevalidate.Runs.edition
#print axioms JsProof.Test262.AtomicRevalidate.lex
#print axioms JsProof.Test262.AtomicRevalidate.args
#print axioms JsProof.Test262.AtomicRevalidate.readProgram
#print axioms JsProof.Test262.AtomicRevalidate.parse
#print axioms JsProof.Test262.AtomicRevalidate.consumed
#print axioms JsProof.Test262.AtomicRevalidate.succeeds
#print axioms JsProof.Test262.AtomicRevalidate.check
#print axioms JsProof.Test262.AtomicRevalidate.AllModes
#print axioms JsProof.Test262.AtomicRevalidate.succeeds_iff
#print axioms JsProof.Test262.AtomicRevalidate.check_iff
#print axioms JsProof.Test262.AtomicRevalidate.Pass
#print axioms JsProof.Test262.AtomicRevalidate.pass_both
#print axioms JsProof.Test262.AtomicRevalidate.pass_sloppy
#print axioms JsProof.Test262.AtomicRevalidate.pass_strict
#print axioms JsProof.Test262.AtomicRevalidate.replay
#print axioms JsProof.Test262.AtomicRevalidate.Pass.observes
