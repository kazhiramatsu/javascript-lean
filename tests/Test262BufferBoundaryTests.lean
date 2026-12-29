import Test262BufferBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferBoundary.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Attempt

def trial (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def supports (s : String) (helper := false) := (trial s).any (approved helper)


def init (old max : String) :=
  "var ab=new ArrayBuffer(" ++ old ++ ",{maxByteLength:" ++ max ++ "});var caught=false;"
def head := "var result;assert.sameValue(typeof ab.resize,'function');try{result=ab.resize("
def catches := ");}catch(_){caught=true;}try{ab.slice();}catch(_){throw "
def failure := "new Test262Error('detached');}"
def checked := "assert(caught || ab.byteLength === "
def last := "assert.sameValue(result,undefined,'result');"
def finish (n : String) := checked ++ n ++ ",'length');" ++ last
def resizeText (length expected : String) :=
  init "3" "5" ++ head ++ length ++ catches ++ failure ++ finish expected
def unresolved (who n : String) :=
  "var sab=new SharedArrayBuffer(4,{maxByteLength:5});var result;" ++
  "assert.sameValue(typeof sab.grow,'function');try{result=" ++ who ++
  ".grow(" ++ n ++ ");}catch(_){}" ++ last

example : supports (resizeText "5" "5") false = true := by kernel_rfl
example : supports (resizeText "" "0") false = true := by kernel_rfl
example : supports (unresolved "ab" "5") true = true := by kernel_rfl
example : (trial (unresolved "ab" "3")).bind (run true) =
  some (.skipped ⟨.missing,0,4⟩) := by kernel_rfl
example : evaluate true "sab" 4 5 3 = some ⟨.caughtRange,1,4⟩ := by kernel_rfl
example : evaluate true "sab" 4 5 4 = some ⟨.returned,1,4⟩ := by kernel_rfl
example : evaluate false "sab" 4 5 5 = some ⟨.returned,1,5⟩ := by kernel_rfl
example : evaluate false "ab" 4 5 5 = some ⟨.missing,0,4⟩ := by kernel_rfl
example : (trial (resizeText "5" "5")).bind (run false) = some (.resize
  ⟨true,.undef,.array 3 (some 5),none,.array 3 none⟩
  ⟨false,.undef,.array 5 (some 5),some 5,.array 5 none⟩) := by kernel_rfl
example : (trial (resizeText "" "0")).bind (run true) = some (.resize
  ⟨true,.undef,.array 3 (some 5),none,.array 3 none⟩
  ⟨false,.undef,.array 0 (some 5),some 0,.array 0 none⟩) := by kernel_rfl

#guard supports (unresolved "ab" "4") true
#guard !supports (unresolved "sab" "4") true
#guard !supports (unresolved "sab" "3") false
#guard !supports (unresolved "ab" "5") false
#guard !supports ("var ab=1;" ++ unresolved "ab" "5") true
#guard !supports (unresolved "ab" "foo()") true
#guard !supports (unresolved "ab" "4" ++ "sab.grow(5);") true
#guard !supports (resizeText "4" "4") true
#guard supports (resizeText "0" "0")
#guard supports (resizeText "3" "3")
#guard supports (resizeText "2" "2")
#guard supports (resizeText "5" "5")
#guard !supports (resizeText "6" "6")
#guard !supports (resizeText "3" "4")
#guard !supports (resizeText "" "3")
#guard !supports (resizeText "-1" "0")
#guard !supports (resizeText "foo()" "0")
#guard supports (init "0" "0" ++ head ++ catches ++ failure ++ finish "0")
#guard !supports (init "4" "2" ++ head ++ catches ++ failure ++ finish "0")
#guard !supports (init "3" "5" ++ head ++ catches ++ "\n" ++ failure ++ finish "0")
#guard !supports (init "3" "5" ++ head ++ catches ++ failure ++
  "assert(caught && ab.byteLength === 0);" ++ last)
#guard !supports (init "3" "5" ++ head ++ catches ++ failure ++
  "assert(caught ||= ab.byteLength === 0);" ++ last)
#guard !supports (init "3" "5" ++ head ++ catches ++ failure ++
  "assert(caught || ab.byteLength === 0);assert.sameValue(result,1);")
#guard !supports (resizeText "3" "3" ++ "ab.resize(2);")


end JsProof.Test262.BufferBoundary.Tests

#print axioms JsProof.Test262.BufferBoundary.environment
#print axioms JsProof.Test262.BufferBoundary.exception
#print axioms JsProof.Test262.BufferBoundary.context
#print axioms JsProof.Test262.BufferBoundary.scope
#print axioms JsProof.Test262.BufferBoundary.getValue
#print axioms JsProof.Test262.BufferBoundary.missing
#print axioms JsProof.Test262.BufferBoundary.declared
#print axioms JsProof.Test262.BufferBoundary.Effect
#print axioms JsProof.Test262.BufferBoundary.Growth
#print axioms JsProof.Test262.BufferBoundary.resulting
#print axioms JsProof.Test262.BufferBoundary.evaluate
#print axioms JsProof.Test262.BufferBoundary.no_invocation
#print axioms JsProof.Test262.BufferBoundary.called_once
#print axioms JsProof.Test262.BufferBoundary.lex
#print axioms JsProof.Test262.BufferBoundary.Init
#print axioms JsProof.Test262.BufferBoundary.Program
#print axioms JsProof.Test262.BufferBoundary.Program.unresolved
#print axioms JsProof.Test262.BufferBoundary.Read.init
#print axioms JsProof.Test262.BufferBoundary.Read.attemptHead
#print axioms JsProof.Test262.BufferBoundary.Read.caught
#print axioms JsProof.Test262.BufferBoundary.Read.last
#print axioms JsProof.Test262.BufferBoundary.Read.unbound
#print axioms JsProof.Test262.BufferBoundary.Read.argument
#print axioms JsProof.Test262.BufferBoundary.Read.resize
#print axioms JsProof.Test262.BufferBoundary.parse
#print axioms JsProof.Test262.BufferBoundary.Init.block
#print axioms JsProof.Test262.BufferBoundary.Init.slots
#print axioms JsProof.Test262.BufferBoundary.Init.ready
#print axioms JsProof.Test262.BufferBoundary.len
#print axioms JsProof.Test262.BufferBoundary.input
#print axioms JsProof.Test262.BufferBoundary.admitted
#print axioms JsProof.Test262.BufferBoundary.Result
#print axioms JsProof.Test262.BufferBoundary.result
#print axioms JsProof.Test262.BufferBoundary.step
#print axioms JsProof.Test262.BufferBoundary.Step
#print axioms JsProof.Test262.BufferBoundary.step_iff
#print axioms JsProof.Test262.BufferBoundary.Step.summary
#print axioms JsProof.Test262.BufferBoundary.Step.sliceCopy
#print axioms JsProof.Test262.BufferBoundary.Pair
#print axioms JsProof.Test262.BufferBoundary.resizeGate
#print axioms JsProof.Test262.BufferBoundary.skipGate
#print axioms JsProof.Test262.BufferBoundary.run
#print axioms JsProof.Test262.BufferBoundary.Runs
#print axioms JsProof.Test262.BufferBoundary.Runs.finished
#print axioms JsProof.Test262.BufferBoundary.run_iff
#print axioms JsProof.Test262.BufferBoundary.Pair.pick
#print axioms JsProof.Test262.BufferBoundary.Runs.every
#print axioms JsProof.Test262.BufferBoundary.Runs.did_not_call
#print axioms JsProof.Test262.BufferBoundary.Runs.uniform
#print axioms JsProof.Test262.BufferBoundary.succeeds
#print axioms JsProof.Test262.BufferBoundary.check
#print axioms JsProof.Test262.BufferBoundary.Effects
#print axioms JsProof.Test262.BufferBoundary.succeeds_iff
#print axioms JsProof.Test262.BufferBoundary.check_iff
#print axioms JsProof.Test262.BufferBoundary.Pass
#print axioms JsProof.Test262.BufferBoundary.pass_both
#print axioms JsProof.Test262.BufferBoundary.pass_sloppy
#print axioms JsProof.Test262.BufferBoundary.pass_strict
#print axioms JsProof.Test262.BufferBoundary.replay
#print axioms JsProof.Test262.BufferBoundary.approved
#print axioms JsProof.Test262.BufferBoundary.Verified
#print axioms JsProof.Test262.BufferBoundary.verified
#print axioms JsProof.Test262.BufferBoundary.Verified.replay
