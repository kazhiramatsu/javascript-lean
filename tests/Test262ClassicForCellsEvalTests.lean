import Test262ClassicForCellsEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForCellsEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def threeNames (name : String) :=
  "probe" ++ name ++ "=function(){return [x,y,z];}"

def query (name index expected : String) :=
  "assert.sameValue(probe" ++ name ++ "()[" ++ index ++ "]," ++ expected ++ ",'check');"

def checks (name y : String) :=
  query name "0" "4" ++ query name "1" y ++ query name "2" "9"

def testProgram (code y : String) :=
  "var " ++ threeNames "Before" ++ ";var probeTest,probeIncr,probeBody;var run=true;" ++
  "for(;run&&(eval('" ++ code ++ "')," ++ threeNames "Test" ++ ");" ++
  "eval('var y=2;')," ++ threeNames "Incr" ++ ")var z=3,_=(" ++ threeNames "Body" ++
  "),run=false;var x=4;var y=8;var z=9;" ++
  checks "Before" "8" ++ checks "Test" "8" ++ checks "Body" y ++ checks "Incr" "8"

example : accepted (testProgram "var x=1;" "8") = true := by kernel_rfl
example : accepted (testProgram "var x=1;" "9") = false := by kernel_rfl

example : accepted (testProgram "var x=1;z=14;" "8") = false := by kernel_rfl
example : accepted (testProgram "var y=1;" "8") = false := by kernel_rfl

def single (code : String) :=
  "var probeBefore=function(){return x;};var probeTest,probeIncr,probeBody;var run=true;" ++
  "for(var _=eval('" ++ code ++ "');run&&(probeTest=function(){return x;});" ++
  "probeIncr=function(){return x;})probeBody=function(){return x;},run=false;var x=17;" ++
  "assert.sameValue(probeBefore(),17,'reference preceding statement');" ++
  "assert.sameValue(probeTest(),17,'reference from \"test\" position');" ++
  "assert.sameValue(probeBody(),17,'reference from statement body');" ++
  "assert.sameValue(probeIncr(),17,'reference from \"increment\" position');" ++
  "assert.sameValue(x,17,'reference following statement');"

example : accepted (single "var x=14;") = true := by kernel_rfl
example : accepted (single "let x=14;") = false := by kernel_rfl
example : accepted (single "var x=14;" ++ "x++;") = false := by kernel_rfl
example : ¬ Pass true (single "var x=14;") := no_strict _


end JsProof.Test262.ClassicForCellsEval.Tests

#print axioms JsProof.Test262.ClassicForCellsEval.Triple
#print axioms JsProof.Test262.ClassicForCellsEval.Plan
#print axioms JsProof.Test262.ClassicForCellsEval.Event
#print axioms JsProof.Test262.ClassicForCellsEval.State
#print axioms JsProof.Test262.ClassicForCellsEval.global
#print axioms JsProof.Test262.ClassicForCellsEval.State.capture
#print axioms JsProof.Test262.ClassicForCellsEval.start
#print axioms JsProof.Test262.ClassicForCellsEval.replace
#print axioms JsProof.Test262.ClassicForCellsEval.replaced
#print axioms JsProof.Test262.ClassicForCellsEval.State.evalX
#print axioms JsProof.Test262.ClassicForCellsEval.State.evalY
#print axioms JsProof.Test262.ClassicForCellsEval.State.stop
#print axioms JsProof.Test262.ClassicForCellsEval.init
#print axioms JsProof.Test262.ClassicForCellsEval.test
#print axioms JsProof.Test262.ClassicForCellsEval.body
#print axioms JsProof.Test262.ClassicForCellsEval.update
#print axioms JsProof.Test262.ClassicForCellsEval.loop
#print axioms JsProof.Test262.ClassicForCellsEval.result
#print axioms JsProof.Test262.ClassicForCellsEval.run
#print axioms JsProof.Test262.ClassicForCellsEval.execution
#print axioms JsProof.Test262.ClassicForCellsEval.head_trace
#print axioms JsProof.Test262.ClassicForCellsEval.body_trace
#print axioms JsProof.Test262.ClassicForCellsEval.memory
#print axioms JsProof.Test262.ClassicForCellsEval.restore
#print axioms JsProof.Test262.ClassicForCellsEval.atSite
#print axioms JsProof.Test262.ClassicForCellsEval.cellSites
#print axioms JsProof.Test262.ClassicForCellsEval.addresses
#print axioms JsProof.Test262.ClassicForCellsEval.reads
#print axioms JsProof.Test262.ClassicForCellsEval.tripleSlots
#print axioms JsProof.Test262.ClassicForCellsEval.fields
#print axioms JsProof.Test262.ClassicForCellsEval.element
#print axioms JsProof.Test262.ClassicForCellsEval.elements
#print axioms JsProof.Test262.ClassicForCellsEval.three
#print axioms JsProof.Test262.ClassicForCellsEval.calls
#print axioms JsProof.Test262.ClassicForCellsEval.answers
#print axioms JsProof.Test262.ClassicForCellsEval.late
#print axioms JsProof.Test262.ClassicForCellsEval.Program
#print axioms JsProof.Test262.ClassicForCellsEval.check
#print axioms JsProof.Test262.ClassicForCellsEval.Observed
#print axioms JsProof.Test262.ClassicForCellsEval.check_iff
#print axioms JsProof.Test262.ClassicForCellsEval.actual
#print axioms JsProof.Test262.ClassicForCellsEval.lex
#print axioms JsProof.Test262.ClassicForCellsEval.assignment
#print axioms JsProof.Test262.ClassicForCellsEval.direct
#print axioms JsProof.Test262.ClassicForCellsEval.complete
#print axioms JsProof.Test262.ClassicForCellsEval.function
#print axioms JsProof.Test262.ClassicForCellsEval.probe
#print axioms JsProof.Test262.ClassicForCellsEval.scalarChecks
#print axioms JsProof.Test262.ClassicForCellsEval.vectorCheck
#print axioms JsProof.Test262.ClassicForCellsEval.row
#print axioms JsProof.Test262.ClassicForCellsEval.vectorChecks
#print axioms JsProof.Test262.ClassicForCellsEval.head
#print axioms JsProof.Test262.ClassicForCellsEval.vector
#print axioms JsProof.Test262.ClassicForCellsEval.parse
#print axioms JsProof.Test262.ClassicForCellsEval.Pass
#print axioms JsProof.Test262.ClassicForCellsEval.pass_sloppy
#print axioms JsProof.Test262.ClassicForCellsEval.replay
#print axioms JsProof.Test262.ClassicForCellsEval.no_strict
