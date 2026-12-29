import Test262AnnexCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexCapture.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def beginGlobal := "var initialBV,currentBV;"
def beginCaller := "var initialBV,currentBV,varBinding;(function(){"
def body := "function f(){initialBV=f;f=5;currentBV=f;return 7;}"
def endCaller := "varBinding=f;f();}());"
def probes (name result middle : String) :=
  "assert.sameValue(initialBV()," ++ result ++ ");assert.sameValue(currentBV," ++ middle ++
  ");assert.sameValue(" ++ name ++ "(),7);"
def direct (b : String) := beginGlobal ++ b ++ "f();" ++ probes "f" "7" "5"

theorem block : test (direct ("{" ++ body ++ "}")) = true := by kernel_rfl
theorem switched : test (direct ("switch(1){default:" ++ body ++ "}")) = true := by kernel_rfl
theorem conditional : test (direct ("if(false)function _f(){}else " ++ body)) = true := by kernel_rfl
theorem wrapped : test (beginCaller ++ "if(true)" ++ body ++ "else function _f(){}" ++
    endCaller ++ probes "varBinding" "7" "5") = true := by kernel_rfl

theorem wrongFirst : test (beginGlobal ++ "{" ++ body ++ "}f();" ++ probes "f" "5" "5") = false := by kernel_rfl
theorem wrongCurrent : test (beginGlobal ++ "{" ++ body ++ "}f();" ++ probes "f" "7" "7") = false := by kernel_rfl
theorem wrongFinal : test (beginCaller ++ "{" ++ body ++ "}" ++ endCaller ++ probes "f" "7" "5") = false := by kernel_rfl
theorem noInitialCall : test (beginGlobal ++ "{" ++ body ++ "}" ++ probes "f" "7" "5") = false := by kernel_rfl
theorem noStore : test (direct "{function f(){return 7;}}") = false := by kernel_rfl
theorem reorder : test (direct "{function f(){currentBV=f;f=5;initialBV=f;return 7;}}") = false := by kernel_rfl
theorem badWrite : test (direct "{function f(){initialBV=f;g=5;currentBV=f;return 7;}}") = false := by kernel_rfl
theorem outside : test (direct ("{initialBV=f;f=5;currentBV=f;function f(){return 7;}}")) = false := by kernel_rfl
theorem inactive : test (direct ("if(true)" ++ body ++ "else function _f(){return 7;}")) = false := by kernel_rfl
theorem returnLine : test (direct "{function f(){initialBV=f;f=5;currentBV=f;return\n7;}}") = false := by kernel_rfl
theorem suffix : test (direct ("{" ++ body ++ "}") ++ "f();") = false := by kernel_rfl


end JsProof.Test262.AnnexCapture.Tests

#print axioms JsProof.Test262.AnnexCapture.Program
#print axioms JsProof.Test262.AnnexCapture.Frame
#print axioms JsProof.Test262.AnnexCapture.call
#print axioms JsProof.Test262.AnnexCapture.Called
#print axioms JsProof.Test262.AnnexCapture.call_iff
#print axioms JsProof.Test262.AnnexCapture.Called.unique
#print axioms JsProof.Test262.AnnexCapture.Called.frames
#print axioms JsProof.Test262.AnnexCapture.Called.result
#print axioms JsProof.Test262.AnnexCapture.Called.samples
#print axioms JsProof.Test262.AnnexCapture.Called.outer
#print axioms JsProof.Test262.AnnexCapture.Called.capture
#print axioms JsProof.Test262.AnnexCapture.exportRef
#print axioms JsProof.Test262.AnnexCapture.Exported
#print axioms JsProof.Test262.AnnexCapture.Exported.read
#print axioms JsProof.Test262.AnnexCapture.Exported.frame
#print axioms JsProof.Test262.AnnexCapture.Live
#print axioms JsProof.Test262.AnnexCapture.Called.visible
#print axioms JsProof.Test262.AnnexCapture.Live.called
#print axioms JsProof.Test262.AnnexCapture.release
#print axioms JsProof.Test262.AnnexCapture.Live.release
#print axioms JsProof.Test262.AnnexCapture.release_ref
#print axioms JsProof.Test262.AnnexCapture.release_cell
#print axioms JsProof.Test262.AnnexCapture.release_checked
#print axioms JsProof.Test262.AnnexCapture.bump
#print axioms JsProof.Test262.AnnexCapture.Live.bump
#print axioms JsProof.Test262.AnnexCapture.Repeat
#print axioms JsProof.Test262.AnnexCapture.Repeat.stable
#print axioms JsProof.Test262.AnnexCapture.available
#print axioms JsProof.Test262.AnnexCapture.Live.can_call
#print axioms JsProof.Test262.AnnexCapture.Live.repeat
#print axioms JsProof.Test262.AnnexCapture.slots
#print axioms JsProof.Test262.AnnexCapture.seed
#print axioms JsProof.Test262.AnnexCapture.capture
#print axioms JsProof.Test262.AnnexCapture.start
#print axioms JsProof.Test262.AnnexCapture.Opened
#print axioms JsProof.Test262.AnnexCapture.start_iff
#print axioms JsProof.Test262.AnnexCapture.opening
#print axioms JsProof.Test262.AnnexCapture.stays
#print axioms JsProof.Test262.AnnexCapture.Opened.copy
#print axioms JsProof.Test262.AnnexCapture.Opened.live
#print axioms JsProof.Test262.AnnexCapture.compare
#print axioms JsProof.Test262.AnnexCapture.compare_iff
#print axioms JsProof.Test262.AnnexCapture.execute
#print axioms JsProof.Test262.AnnexCapture.Steps
#print axioms JsProof.Test262.AnnexCapture.execute_iff
#print axioms JsProof.Test262.AnnexCapture.run
#print axioms JsProof.Test262.AnnexCapture.Runs
#print axioms JsProof.Test262.AnnexCapture.run_iff
#print axioms JsProof.Test262.AnnexCapture.Runs.unique
#print axioms JsProof.Test262.AnnexCapture.Effects
#print axioms JsProof.Test262.AnnexCapture.effects
#print axioms JsProof.Test262.AnnexCapture.Runs.observed
#print axioms JsProof.Test262.AnnexCapture.Runs.reusable
#print axioms JsProof.Test262.AnnexCapture.lex
#print axioms JsProof.Test262.AnnexCapture.writes
#print axioms JsProof.Test262.AnnexCapture.extract
#print axioms JsProof.Test262.AnnexCapture.Extracted
#print axioms JsProof.Test262.AnnexCapture.extracted
#print axioms JsProof.Test262.AnnexCapture.parseHead
#print axioms JsProof.Test262.AnnexCapture.firstCall
#print axioms JsProof.Test262.AnnexCapture.probe
#print axioms JsProof.Test262.AnnexCapture.finalName
#print axioms JsProof.Test262.AnnexCapture.parse
#print axioms JsProof.Test262.AnnexCapture.parsed
#print axioms JsProof.Test262.AnnexCapture.check
#print axioms JsProof.Test262.AnnexCapture.check_iff
#print axioms JsProof.Test262.AnnexCapture.Pass
#print axioms JsProof.Test262.AnnexCapture.pass_sloppy
#print axioms JsProof.Test262.AnnexCapture.replay
#print axioms JsProof.Test262.AnnexCapture.no_strict
#print axioms JsProof.Test262.AnnexCapture.Pass.observes
#print axioms JsProof.Test262.AnnexCapture.Tests.block
#print axioms JsProof.Test262.AnnexCapture.Tests.switched
#print axioms JsProof.Test262.AnnexCapture.Tests.conditional
#print axioms JsProof.Test262.AnnexCapture.Tests.wrapped
#print axioms JsProof.Test262.AnnexCapture.Tests.wrongFirst
#print axioms JsProof.Test262.AnnexCapture.Tests.wrongCurrent
#print axioms JsProof.Test262.AnnexCapture.Tests.wrongFinal
#print axioms JsProof.Test262.AnnexCapture.Tests.noInitialCall
#print axioms JsProof.Test262.AnnexCapture.Tests.noStore
#print axioms JsProof.Test262.AnnexCapture.Tests.reorder
#print axioms JsProof.Test262.AnnexCapture.Tests.badWrite
#print axioms JsProof.Test262.AnnexCapture.Tests.outside
#print axioms JsProof.Test262.AnnexCapture.Tests.inactive
#print axioms JsProof.Test262.AnnexCapture.Tests.returnLine
#print axioms JsProof.Test262.AnnexCapture.Tests.suffix
