import Test262ClassicForCells
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForCells.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def captureX (name : String) :=
  "probe" ++ name ++ "=function(){return x;}"

def head := "for(let x=11;"

def ending :=
  captureX "Incr" ++ ")" ++ captureX "Body" ++ ",run=false;"

def checkSite (name value message : String) :=
  "assert.sameValue(probe" ++ name ++ "()," ++ value ++ message ++ ");"

def test := checkSite "Test" "11" ",'reference from \"test\" position'"
def incr := checkSite "Incr" "11" ",'reference from \"increment\" position'"
def stmt := checkSite "Body" "11" ",'reference from statement body'"

def closeCode (x : String) :=
  "let x=12;var run=true;var probeTest,probeIncr,probeBody;" ++
  head ++ "(" ++ captureX "Test" ++ ")&&run;" ++ ending ++ stmt ++ incr ++ test ++
  "assert.sameValue(x," ++ x ++ ");"

example : accepted (closeCode "12") = true := by kernel_rfl
example : accepted (closeCode "11") = false := by kernel_rfl

def bodyCode (x : String) :=
  "var probeBefore,probeTest,probeIncr,probeBody;var run=true;" ++
  "for(let x=8,_=" ++ captureX "Before" ++ ";run&&(x=11," ++ captureX "Test" ++ ");" ++
  ending ++ checkSite "Before" x "" ++ test ++ stmt ++ incr

def openCode (d : String) :=
  "let x=8;var " ++ captureX "Before" ++ ";var probeDecl,probeTest,probeIncr,probeBody;" ++
  "var run=true;for(let x=11,_=" ++ captureX "Decl" ++ ";run&&(" ++ captureX "Test" ++ ");" ++
  ending ++ checkSite "Before" "8" "" ++ checkSite "Decl" d ",'reference from LexicalDeclaration'" ++
  test ++ stmt ++ incr

def two (x : String) :=
  "var probeFirst;var probeSecond=null;for(let x=1;probeSecond===null;x=4)" ++
  "if(!probeFirst)" ++ captureX "First" ++ ";else " ++ captureX "Second" ++
  ";" ++ checkSite "First" x "" ++ checkSite "Second" "4" ""

example : accepted (bodyCode "8") = true := by kernel_rfl
example : accepted (bodyCode "11") = false := by kernel_rfl
example : accepted (openCode "11") = true := by kernel_rfl
example : accepted (openCode "8") = false := by kernel_rfl
example : accepted (two "1") = true := by kernel_rfl
example : accepted (two "4") = false := by kernel_rfl
example : accepted (two "1" ++ "var x;") = false := by kernel_rfl

example : (result (.boundary .undef .undef)).state.address .first ≠
    (result (.boundary .undef .undef)).state.address .second :=
  (carried _ _).2.2

example : (result (.closing .undef .undef)).state.address .test =
    (result (.closing .undef .undef)).state.address .update := (final_test _ _).2.1


end JsProof.Test262.ClassicForCells.Tests

#print axioms JsProof.Test262.ClassicForCells.Cell
#print axioms JsProof.Test262.ClassicForCells.Cell.start
#print axioms JsProof.Test262.ClassicForCells.Cell.env
#print axioms JsProof.Test262.ClassicForCells.Cell.memory
#print axioms JsProof.Test262.ClassicForCells.Cell.capture
#print axioms JsProof.Test262.ClassicForCells.Cell.address
#print axioms JsProof.Test262.ClassicForCells.Cell.leave
#print axioms JsProof.Test262.ClassicForCells.Cell.copy
#print axioms JsProof.Test262.ClassicForCells.Cell.write
#print axioms JsProof.Test262.ClassicForCells.live
#print axioms JsProof.Test262.ClassicForCells.live_write
#print axioms JsProof.Test262.ClassicForCells.fresh
#print axioms JsProof.Test262.ClassicForCells.immutable
#print axioms JsProof.Test262.ClassicForCells.freezes
#print axioms JsProof.Test262.ClassicForCells.Advance
#print axioms JsProof.Test262.ClassicForCells.Advance.preserves
#print axioms JsProof.Test262.ClassicForCells.retired
#print axioms JsProof.Test262.ClassicForCells.Form
#print axioms JsProof.Test262.ClassicForCells.Site
#print axioms JsProof.Test262.ClassicForCells.Table
#print axioms JsProof.Test262.ClassicForCells.lookup
#print axioms JsProof.Test262.ClassicForCells.State
#print axioms JsProof.Test262.ClassicForCells.State.capture
#print axioms JsProof.Test262.ClassicForCells.State.invoke
#print axioms JsProof.Test262.ClassicForCells.State.address
#print axioms JsProof.Test262.ClassicForCells.launch
#print axioms JsProof.Test262.ClassicForCells.prepare
#print axioms JsProof.Test262.ClassicForCells.copy
#print axioms JsProof.Test262.ClassicForCells.State.write
#print axioms JsProof.Test262.ClassicForCells.write_allowed
#print axioms JsProof.Test262.ClassicForCells.flag
#print axioms JsProof.Test262.ClassicForCells.test
#print axioms JsProof.Test262.ClassicForCells.body
#print axioms JsProof.Test262.ClassicForCells.update
#print axioms JsProof.Test262.ClassicForCells.loop
#print axioms JsProof.Test262.ClassicForCells.steps
#print axioms JsProof.Test262.ClassicForCells.result
#print axioms JsProof.Test262.ClassicForCells.run
#print axioms JsProof.Test262.ClassicForCells.executed
#print axioms JsProof.Test262.ClassicForCells.exact
#print axioms JsProof.Test262.ClassicForCells.observed
#print axioms JsProof.Test262.ClassicForCells.addresses
#print axioms JsProof.Test262.ClassicForCells.calls
#print axioms JsProof.Test262.ClassicForCells.values
#print axioms JsProof.Test262.ClassicForCells.sites
#print axioms JsProof.Test262.ClassicForCells.phases
#print axioms JsProof.Test262.ClassicForCells.values_at_exit
#print axioms JsProof.Test262.ClassicForCells.final_test
#print axioms JsProof.Test262.ClassicForCells.carried
#print axioms JsProof.Test262.ClassicForCells.short_circuit
#print axioms JsProof.Test262.ClassicForCells.Program
#print axioms JsProof.Test262.ClassicForCells.check
#print axioms JsProof.Test262.ClassicForCells.Observed
#print axioms JsProof.Test262.ClassicForCells.check_iff
#print axioms JsProof.Test262.ClassicForCells.lex
#print axioms JsProof.Test262.ClassicForCells.call
#print axioms JsProof.Test262.ClassicForCells.boundary
#print axioms JsProof.Test262.ClassicForCells.vars
#print axioms JsProof.Test262.ClassicForCells.runFlag
#print axioms JsProof.Test262.ClassicForCells.introHead
#print axioms JsProof.Test262.ClassicForCells.startCapture
#print axioms JsProof.Test262.ClassicForCells.testCapture
#print axioms JsProof.Test262.ClassicForCells.guarded
#print axioms JsProof.Test262.ClassicForCells.trailing
#print axioms JsProof.Test262.ClassicForCells.testProbe
#print axioms JsProof.Test262.ClassicForCells.bodyProbe
#print axioms JsProof.Test262.ClassicForCells.incrProbe
#print axioms JsProof.Test262.ClassicForCells.openChecks
#print axioms JsProof.Test262.ClassicForCells.change
#print axioms JsProof.Test262.ClassicForCells.opening
#print axioms JsProof.Test262.ClassicForCells.closing
#print axioms JsProof.Test262.ClassicForCells.parse
#print axioms JsProof.Test262.ClassicForCells.Pass
#print axioms JsProof.Test262.ClassicForCells.pass_both
#print axioms JsProof.Test262.ClassicForCells.replay
