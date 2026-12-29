import Test262AnnexParameter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexParameter.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def branch := "if(false)function _f(){}else function f(){return 4;}"
def wrapper (formal start arg first second : String) :=
  "var init,after;(function(" ++ formal ++ "){" ++ start ++ "init=f;" ++ branch ++
  "after=f;}(" ++ arg ++ "));assert.sameValue(init," ++ first ++
  ");assert.sameValue(after," ++ second ++ ");"
def init (value after : String) :=
  "var init,changed;(function(){init=f;f=" ++ value ++ ";changed=f;" ++ branch ++
  "}());assert.sameValue(init,undefined);assert.sameValue(changed," ++ after ++ ");"
def missing := "assert.throws(ReferenceError,function(){f;});"
def direct (after : String) :=
  "let f=8;assert.sameValue(f,8);switch(1){default:function f(){}}assert.sameValue(f," ++ after ++ ");"

theorem lexical : test (direct "8") = true := by kernel_rfl
theorem lexicalInside : test (wrapper "" "let f=17;" "" "17" "17") = true := by kernel_rfl
theorem supplied : test (wrapper "f" "" "3" "3" "3") = true := by kernel_rfl
theorem omitted : test (wrapper "f" "" "" "undefined" "undefined") = true := by kernel_rfl
theorem fallback : test (wrapper "f=81" "" "" "81" "81") = true := by kernel_rfl
theorem overrides : test (wrapper "f=81" "" "0" "0" "0") = true := by kernel_rfl
theorem mutable : test (init "42" "42" ++ missing) = true := by kernel_rfl

theorem rebound : test (direct "4") = false := by kernel_rfl
theorem wrongArg : test (wrapper "f" "" "2" "2" "4") = false := by kernel_rfl
theorem wrongDefault : test (wrapper "f=17" "" "0" "17" "17") = false := by kernel_rfl
theorem duplicateLexical : test (wrapper "f" "let f=2;" "2" "2" "2") = false := by kernel_rfl
theorem unsupportedFormal : test (wrapper "g" "" "1" "1" "1") = false := by kernel_rfl
theorem incomplete : test (init "9" "9") = false := by kernel_rfl
theorem callbackMismatch : test (init "9" "9" ++ "assert.throws(ReferenceError,function(){after;});") = false := by kernel_rfl
theorem valueMismatch : test (init "9" "3" ++ missing) = false := by kernel_rfl
theorem suffix : test (direct "8" ++ "f=1;") = false := by kernel_rfl


end JsProof.Test262.AnnexParameter.Tests

#print axioms JsProof.Test262.AnnexParameter.declare
#print axioms JsProof.Test262.AnnexParameter.Slot
#print axioms JsProof.Test262.AnnexParameter.store
#print axioms JsProof.Test262.AnnexParameter.Stored
#print axioms JsProof.Test262.AnnexParameter.stored_iff
#print axioms JsProof.Test262.AnnexParameter.Slot.read
#print axioms JsProof.Test262.AnnexParameter.Slot.store
#print axioms JsProof.Test262.AnnexParameter.Slot.keep
#print axioms JsProof.Test262.AnnexParameter.Stored.frames
#print axioms JsProof.Test262.AnnexParameter.Stored.cell
#print axioms JsProof.Test262.AnnexParameter.Slot.aliases
#print axioms JsProof.Test262.AnnexParameter.assertValue
#print axioms JsProof.Test262.AnnexParameter.asserted_iff
#print axioms JsProof.Test262.AnnexParameter.Origin
#print axioms JsProof.Test262.AnnexParameter.argument
#print axioms JsProof.Test262.AnnexParameter.Origin.home
#print axioms JsProof.Test262.AnnexParameter.Origin.path
#print axioms JsProof.Test262.AnnexParameter.Origin.first
#print axioms JsProof.Test262.AnnexParameter.Origin.second
#print axioms JsProof.Test262.AnnexParameter.Origin.slot
#print axioms JsProof.Test262.AnnexParameter.Origin.slots
#print axioms JsProof.Test262.AnnexParameter.Origin.localEntry
#print axioms JsProof.Test262.AnnexParameter.Origin.lexical
#print axioms JsProof.Test262.AnnexParameter.Origin.outerParam
#print axioms JsProof.Test262.AnnexParameter.load
#print axioms JsProof.Test262.AnnexParameter.seed
#print axioms JsProof.Test262.AnnexParameter.initial
#print axioms JsProof.Test262.AnnexParameter.allowed_iff
#print axioms JsProof.Test262.AnnexParameter.initial_seed
#print axioms JsProof.Test262.AnnexParameter.slot_seed
#print axioms JsProof.Test262.AnnexParameter.initial_cell
#print axioms JsProof.Test262.AnnexParameter.first_read
#print axioms JsProof.Test262.AnnexParameter.setup_slots
#print axioms JsProof.Test262.AnnexParameter.Program
#print axioms JsProof.Test262.AnnexParameter.sample
#print axioms JsProof.Test262.AnnexParameter.Sample
#print axioms JsProof.Test262.AnnexParameter.sample_iff
#print axioms JsProof.Test262.AnnexParameter.Sample.direct
#print axioms JsProof.Test262.AnnexParameter.Sample.capture
#print axioms JsProof.Test262.AnnexParameter.Sample.preserved
#print axioms JsProof.Test262.AnnexParameter.between
#print axioms JsProof.Test262.AnnexParameter.Interval
#print axioms JsProof.Test262.AnnexParameter.between_iff
#print axioms JsProof.Test262.AnnexParameter.Flow
#print axioms JsProof.Test262.AnnexParameter.Flow.count
#print axioms JsProof.Test262.AnnexParameter.Flow.first
#print axioms JsProof.Test262.AnnexParameter.Flow.preserved
#print axioms JsProof.Test262.AnnexParameter.Flow.snapshot
#print axioms JsProof.Test262.AnnexParameter.second_eq
#print axioms JsProof.Test262.AnnexParameter.from_entry
#print axioms JsProof.Test262.AnnexParameter.Flow.direct
#print axioms JsProof.Test262.AnnexParameter.Captured
#print axioms JsProof.Test262.AnnexParameter.Flow.recorded
#print axioms JsProof.Test262.AnnexParameter.verify
#print axioms JsProof.Test262.AnnexParameter.Program.extra
#print axioms JsProof.Test262.AnnexParameter.Program.count
#print axioms JsProof.Test262.AnnexParameter.finish
#print axioms JsProof.Test262.AnnexParameter.End
#print axioms JsProof.Test262.AnnexParameter.verify_iff
#print axioms JsProof.Test262.AnnexParameter.finish_iff
#print axioms JsProof.Test262.AnnexParameter.run
#print axioms JsProof.Test262.AnnexParameter.Runs
#print axioms JsProof.Test262.AnnexParameter.run_iff
#print axioms JsProof.Test262.AnnexParameter.Runs.unique
#print axioms JsProof.Test262.AnnexParameter.Runs.correct
#print axioms JsProof.Test262.AnnexParameter.lex
#print axioms JsProof.Test262.AnnexParameter.assignment
#print axioms JsProof.Test262.AnnexParameter.initializeLet
#print axioms JsProof.Test262.AnnexParameter.compare
#print axioms JsProof.Test262.AnnexParameter.global
#print axioms JsProof.Test262.AnnexParameter.start
#print axioms JsProof.Test262.AnnexParameter.writable
#print axioms JsProof.Test262.AnnexParameter.Head
#print axioms JsProof.Test262.AnnexParameter.head
#print axioms JsProof.Test262.AnnexParameter.invocation
#print axioms JsProof.Test262.AnnexParameter.Head.resolve
#print axioms JsProof.Test262.AnnexParameter.wrapper
#print axioms JsProof.Test262.AnnexParameter.parse
#print axioms JsProof.Test262.AnnexParameter.check
#print axioms JsProof.Test262.AnnexParameter.check_iff
#print axioms JsProof.Test262.AnnexParameter.Pass
#print axioms JsProof.Test262.AnnexParameter.pass_sloppy
#print axioms JsProof.Test262.AnnexParameter.replay
#print axioms JsProof.Test262.AnnexParameter.no_strict
#print axioms JsProof.Test262.AnnexParameter.Pass.observes
#print axioms JsProof.Test262.AnnexParameter.Pass.protected
#print axioms JsProof.Test262.AnnexParameter.Tests.lexical
#print axioms JsProof.Test262.AnnexParameter.Tests.lexicalInside
#print axioms JsProof.Test262.AnnexParameter.Tests.supplied
#print axioms JsProof.Test262.AnnexParameter.Tests.omitted
#print axioms JsProof.Test262.AnnexParameter.Tests.fallback
#print axioms JsProof.Test262.AnnexParameter.Tests.overrides
#print axioms JsProof.Test262.AnnexParameter.Tests.mutable
#print axioms JsProof.Test262.AnnexParameter.Tests.rebound
#print axioms JsProof.Test262.AnnexParameter.Tests.wrongArg
#print axioms JsProof.Test262.AnnexParameter.Tests.wrongDefault
#print axioms JsProof.Test262.AnnexParameter.Tests.duplicateLexical
#print axioms JsProof.Test262.AnnexParameter.Tests.unsupportedFormal
#print axioms JsProof.Test262.AnnexParameter.Tests.incomplete
#print axioms JsProof.Test262.AnnexParameter.Tests.callbackMismatch
#print axioms JsProof.Test262.AnnexParameter.Tests.valueMismatch
#print axioms JsProof.Test262.AnnexParameter.Tests.suffix
