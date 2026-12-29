import Test262AnnexScript
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexScript.Tests

def test (s : String) (terminalSwitch : Bool := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkKind terminalSwitch p

def first := "{function f(){return 17;}}"
def second := "if(false)function _f(){}else function f(){return 8;}"
def switched := "switch(1){case 1:function f(){return 6;}}"
def hoisted := "function f(){return 22;}"
def kind := "assert.sameValue(typeof f,'function');"
def wrapper (s : String) := "var init;(function(){" ++ s ++ "}());"
def before := "assert.sameValue(f,undefined);"

theorem twoCalls : test (first ++ "assert.sameValue(f(),17);" ++ second ++ kind ++
    "assert.sameValue(f(),8);") = true := by kernel_rfl
theorem early : test ("assert.sameValue(f(),22);" ++ first ++ hoisted) true = true := by kernel_rfl
theorem later : test (first ++ "assert.sameValue(f(),17);" ++ hoisted) = true := by kernel_rfl
theorem existing : test ("var f=4;assert.sameValue(f,4);" ++ first) true = true := by kernel_rfl
theorem overwrite : test (first ++ "assert.sameValue(f(),17);var f=4;assert.sameValue(f,4);") = true := by kernel_rfl
theorem globalBefore : test (before ++ first ++ second) true = true := by kernel_rfl
theorem snapshot : test (wrapper ("init=f;" ++ first ++ hoisted) ++
    "assert.sameValue(init(),22);") = true := by kernel_rfl
theorem retained : test (wrapper (first ++ "init=f;" ++ second ++ "var f=5;") ++
    "assert.sameValue(init(),17);") = true := by kernel_rfl
theorem switchInWrapper : test (wrapper ("init=f;" ++ switched) ++ "assert.sameValue(init,undefined);") = true := by kernel_rfl
theorem switchFollowed : test (switched ++ "assert.sameValue(f(),6);") = true := by kernel_rfl
theorem switchLast : test (before ++ switched) true = true := by kernel_rfl
theorem declarationCarry : test ("assert.sameValue(f(),22);" ++ switched ++ hoisted) true = true := by kernel_rfl
theorem switchLastGuard : test (before ++ switched) = false := by kernel_rfl
theorem switchFollowedGuard : test (switched ++ kind) true = false := by kernel_rfl
theorem captureMismatch : test (wrapper (first ++ "after=f;") ++ "assert.sameValue(init(),17);") = false := by kernel_rfl
theorem captureTwice : test (wrapper (first ++ "init=f;init=f;") ++ "assert.sameValue(init(),17);") = false := by kernel_rfl
theorem localAfterReturn : test (wrapper (first ++ "init=f;") ++ "assert.sameValue(f(),17);") = false := by kernel_rfl
theorem notHoisted : test (before ++ first ++ hoisted) = false := by kernel_rfl
theorem noChecks : test first = false := by kernel_rfl
theorem noBlock : test (hoisted ++ kind) = false := by kernel_rfl
theorem malformed : test (first ++ kind ++ "var g;") = false := by kernel_rfl
theorem overwritten : test (first ++ second ++ "assert.sameValue(f(),17);") = false := by kernel_rfl
theorem changedAfterSwitch : test (before ++ switched ++ "var f=9;") true = false := by kernel_rfl
theorem rawBlock : test (before ++ first) true = true := by kernel_rfl
theorem rawBlockOrdinary : test (before ++ first) = false := by kernel_rfl
theorem rawIf : test (before ++ second) true = true := by kernel_rfl
theorem rawIfOrdinary : test (before ++ second) = false := by kernel_rfl
theorem rawIfAfterWrite : test (before ++ second ++ "var f=9;") true = false := by kernel_rfl
theorem rawBlockAfterWrite : test (before ++ first ++ "var f=9;") true = false := by kernel_rfl
theorem ifCaptured : test (wrapper ("init=f;" ++ second) ++ "assert.sameValue(init,undefined);") = true := by kernel_rfl
theorem followedByProbe : test (before ++ first ++ "assert.sameValue(f(),17);") true = false := by kernel_rfl


end JsProof.Test262.AnnexScript.Tests

#print axioms JsProof.Test262.AnnexScript.Saved
#print axioms JsProof.Test262.AnnexScript.Saved.frame
#print axioms JsProof.Test262.AnnexScript.alloc_index
#print axioms JsProof.Test262.AnnexScript.alloc_size
#print axioms JsProof.Test262.AnnexScript.allocated
#print axioms JsProof.Test262.AnnexScript.Saved.older
#print axioms JsProof.Test262.AnnexScript.Saved.alloc
#print axioms JsProof.Test262.AnnexScript.installed
#print axioms JsProof.Test262.AnnexScript.Saved.step
#print axioms JsProof.Test262.AnnexScript.Saved.trace
#print axioms JsProof.Test262.AnnexScript.installed_persists
#print axioms JsProof.Test262.AnnexScript.distinct_calls
#print axioms JsProof.Test262.AnnexScript.ValueAt
#print axioms JsProof.Test262.AnnexScript.ValueAt.atCell
#print axioms JsProof.Test262.AnnexScript.initial
#print axioms JsProof.Test262.AnnexScript.update
#print axioms JsProof.Test262.AnnexScript.final
#print axioms JsProof.Test262.AnnexScript.written
#print axioms JsProof.Test262.AnnexScript.installed_value
#print axioms JsProof.Test262.AnnexScript.skipped
#print axioms JsProof.Test262.AnnexScript.entry
#print axioms JsProof.Test262.AnnexScript.different
#print axioms JsProof.Test262.AnnexScript.snapshot_preserved
#print axioms JsProof.Test262.AnnexScript.ValueAt.present
#print axioms JsProof.Test262.AnnexScript.advance
#print axioms JsProof.Test262.AnnexScript.sequence
#print axioms JsProof.Test262.AnnexScript.outcome
#print axioms JsProof.Test262.AnnexScript.Policy
#print axioms JsProof.Test262.AnnexScript.payload
#print axioms JsProof.Test262.AnnexScript.Follows
#print axioms JsProof.Test262.AnnexScript.standard
#print axioms JsProof.Test262.AnnexScript.step_payload
#print axioms JsProof.Test262.AnnexScript.follows_iff
#print axioms JsProof.Test262.AnnexScript.Follows.change
#print axioms JsProof.Test262.AnnexScript.Follows.state
#print axioms JsProof.Test262.AnnexScript.Follows.verified
#print axioms JsProof.Test262.AnnexScript.terminal
#print axioms JsProof.Test262.AnnexScript.published
#print axioms JsProof.Test262.AnnexScript.published_eq
#print axioms JsProof.Test262.AnnexScript.agreement
#print axioms JsProof.Test262.AnnexScript.Carries
#print axioms JsProof.Test262.AnnexScript.carries_later
#print axioms JsProof.Test262.AnnexScript.carries_step
#print axioms JsProof.Test262.AnnexScript.diagnostic
#print axioms JsProof.Test262.AnnexScript.alternate_result
#print axioms JsProof.Test262.AnnexScript.Program
#print axioms JsProof.Test262.AnnexScript.Program.home
#print axioms JsProof.Test262.AnnexScript.Program.rest
#print axioms JsProof.Test262.AnnexScript.Program.count
#print axioms JsProof.Test262.AnnexScript.Program.switch
#print axioms JsProof.Test262.AnnexScript.Program.resume
#print axioms JsProof.Test262.AnnexScript.Program.valid
#print axioms JsProof.Test262.AnnexScript.valid_iff
#print axioms JsProof.Test262.AnnexScript.run
#print axioms JsProof.Test262.AnnexScript.Executed
#print axioms JsProof.Test262.AnnexScript.Runs
#print axioms JsProof.Test262.AnnexScript.run_iff
#print axioms JsProof.Test262.AnnexScript.unique
#print axioms JsProof.Test262.AnnexScript.setup_hidden
#print axioms JsProof.Test262.AnnexScript.claims_after
#print axioms JsProof.Test262.AnnexScript.Executed.observed
#print axioms JsProof.Test262.AnnexScript.checks_frame
#print axioms JsProof.Test262.AnnexScript.Executed.environment
#print axioms JsProof.Test262.AnnexScript.Executed.saved
#print axioms JsProof.Test262.AnnexScript.switch_iff
#print axioms JsProof.Test262.AnnexScript.Executed.global
#print axioms JsProof.Test262.AnnexScript.Executed.agree
#print axioms JsProof.Test262.AnnexScript.Executed.diagnose
#print axioms JsProof.Test262.AnnexScript.lex
#print axioms JsProof.Test262.AnnexScript.matchesSlot
#print axioms JsProof.Test262.AnnexScript.inside
#print axioms JsProof.Test262.AnnexScript.captures
#print axioms JsProof.Test262.AnnexScript.outside
#print axioms JsProof.Test262.AnnexScript.nested
#print axioms JsProof.Test262.AnnexScript.assertions
#print axioms JsProof.Test262.AnnexScript.wrapper
#print axioms JsProof.Test262.AnnexScript.global
#print axioms JsProof.Test262.AnnexScript.parse
#print axioms JsProof.Test262.AnnexScript.Inside
#print axioms JsProof.Test262.AnnexScript.nested_complete
#print axioms JsProof.Test262.AnnexScript.Outside
#print axioms JsProof.Test262.AnnexScript.assertions_complete
#print axioms JsProof.Test262.AnnexScript.wrapper_complete
#print axioms JsProof.Test262.AnnexScript.global_complete
#print axioms JsProof.Test262.AnnexScript.direct
#print axioms JsProof.Test262.AnnexScript.issued_step
#print axioms JsProof.Test262.AnnexScript.issued
#print axioms JsProof.Test262.AnnexScript.Runs.identity
#print axioms JsProof.Test262.AnnexScript.Selected
#print axioms JsProof.Test262.AnnexScript.selectCase
#print axioms JsProof.Test262.AnnexScript.select_iff
#print axioms JsProof.Test262.AnnexScript.checkKind
#print axioms JsProof.Test262.AnnexScript.Verified
#print axioms JsProof.Test262.AnnexScript.check_iff
#print axioms JsProof.Test262.AnnexScript.Pass
#print axioms JsProof.Test262.AnnexScript.pass_sloppy
#print axioms JsProof.Test262.AnnexScript.replay
#print axioms JsProof.Test262.AnnexScript.no_strict
#print axioms JsProof.Test262.AnnexScript.Pass.observes
#print axioms JsProof.Test262.AnnexScript.Pass.unaffected
#print axioms JsProof.Test262.AnnexScript.Pass.sensitive
#print axioms JsProof.Test262.AnnexScript.Tests.twoCalls
#print axioms JsProof.Test262.AnnexScript.Tests.early
#print axioms JsProof.Test262.AnnexScript.Tests.later
#print axioms JsProof.Test262.AnnexScript.Tests.existing
#print axioms JsProof.Test262.AnnexScript.Tests.overwrite
#print axioms JsProof.Test262.AnnexScript.Tests.globalBefore
#print axioms JsProof.Test262.AnnexScript.Tests.snapshot
#print axioms JsProof.Test262.AnnexScript.Tests.retained
#print axioms JsProof.Test262.AnnexScript.Tests.switchInWrapper
#print axioms JsProof.Test262.AnnexScript.Tests.switchFollowed
#print axioms JsProof.Test262.AnnexScript.Tests.switchLast
#print axioms JsProof.Test262.AnnexScript.Tests.declarationCarry
#print axioms JsProof.Test262.AnnexScript.Tests.switchLastGuard
#print axioms JsProof.Test262.AnnexScript.Tests.switchFollowedGuard
#print axioms JsProof.Test262.AnnexScript.Tests.captureMismatch
#print axioms JsProof.Test262.AnnexScript.Tests.captureTwice
#print axioms JsProof.Test262.AnnexScript.Tests.localAfterReturn
#print axioms JsProof.Test262.AnnexScript.Tests.notHoisted
#print axioms JsProof.Test262.AnnexScript.Tests.noChecks
#print axioms JsProof.Test262.AnnexScript.Tests.noBlock
#print axioms JsProof.Test262.AnnexScript.Tests.malformed
#print axioms JsProof.Test262.AnnexScript.Tests.overwritten
#print axioms JsProof.Test262.AnnexScript.Tests.changedAfterSwitch
#print axioms JsProof.Test262.AnnexScript.Tests.rawBlock
#print axioms JsProof.Test262.AnnexScript.Tests.rawBlockOrdinary
#print axioms JsProof.Test262.AnnexScript.Tests.rawIf
#print axioms JsProof.Test262.AnnexScript.Tests.rawIfOrdinary
#print axioms JsProof.Test262.AnnexScript.Tests.rawIfAfterWrite
#print axioms JsProof.Test262.AnnexScript.Tests.rawBlockAfterWrite
#print axioms JsProof.Test262.AnnexScript.Tests.ifCaptured
#print axioms JsProof.Test262.AnnexScript.Tests.followedByProbe
