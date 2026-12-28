import Test262ClassicForContinue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForContinue.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def record (expr : String) := "probes.push(function(){return " ++ expr ++ ";});"
def scenario (loop expected : String) :=
  "var probes=[];" ++ loop ++
  "assert.compareArray(probes.map(function(f){return f();}),[" ++ expected ++ "]);"

def change := "for(let i=0;i<3;){ " ++ record "i" ++ "i++;continue;}"
def nested (label : String) :=
  "outer:for(let i=0;i<2;i++){for(let j=0;j<2;j++){if(j>i)continue " ++ label ++ ";" ++
    record "i+':'+j" ++ "}}"

example : accepted (scenario change "1,2,3") = true := by kernel_rfl
example : accepted (scenario (nested "outer") "'0:0','1:0','1:1'") = true := by kernel_rfl

def regular (work : String) := "for(let i=0;i<2;i++){" ++ work ++ "}"
def stop := "continue;"
def skipOdd := "if(i%2)continue;"
def cleanup := regular ("try{" ++ record "i" ++ stop ++ "}finally{" ++ record "'f'+i" ++ "}")
def pushes := regular (record "i" ++ stop)
def labelled := "label:" ++ regular (record "i" ++ "continue label;")
def filtered := regular (skipOdd ++ record "i")
def conditional := regular (record "i" ++ skipOdd)

example : accepted (scenario pushes "0,1") = true := by kernel_rfl
example : accepted (scenario labelled "0,1") = true := by kernel_rfl
example : accepted (scenario change "0,1,2") = false := by kernel_rfl
example : accepted (scenario cleanup "0,'f0',1,'f1'") = true := by kernel_rfl
example : accepted (scenario cleanup "0,1") = false := by kernel_rfl
example : accepted (scenario filtered "0") = true := by kernel_rfl
example : accepted (scenario conditional "0,1") = true := by kernel_rfl
example : accepted (scenario (nested "inner") "'0:0','1:0','1:1'") = false := by kernel_rfl
example : accepted (scenario (nested "\nouter") "'0:0','1:0','1:1'") = false := by kernel_rfl
example : accepted (scenario (regular (record "\ni" ++ stop)) "0,1") = false := by kernel_rfl
example : accepted (scenario (regular (record "i" ++ "i\n++;continue;")) "1") = false :=
  by kernel_rfl
example : accepted (scenario pushes "0,1" ++ "probes=[];") = false := by kernel_rfl
example : accepted "var probes=[];" = false := by kernel_rfl
example : accepted (scenario pushes "0,1" ++ "probes=[];" ++ filtered ++
  "assert.compareArray(probes.map(function(f){return f();}),[0],'filtered');") =
  true := by kernel_rfl


end JsProof.Test262.ClassicForContinue.Tests

#print axioms JsProof.Test262.ClassicForContinue.Plan
#print axioms JsProof.Test262.ClassicForContinue.Plan.counter
#print axioms JsProof.Test262.ClassicForContinue.Plan.loop
#print axioms JsProof.Test262.ClassicForContinue.Plan.run
#print axioms JsProof.Test262.ClassicForContinue.entry
#print axioms JsProof.Test262.ClassicForContinue.tick
#print axioms JsProof.Test262.ClassicForContinue.transfer
#print axioms JsProof.Test262.ClassicForContinue.execution
#print axioms JsProof.Test262.ClassicForContinue.remaining
#print axioms JsProof.Test262.ClassicForContinue.test_iff
#print axioms JsProof.Test262.ClassicForContinue.Index
#print axioms JsProof.Test262.ClassicForContinue.Index.cell
#print axioms JsProof.Test262.ClassicForContinue.Index.copy
#print axioms JsProof.Test262.ClassicForContinue.Index.bump
#print axioms JsProof.Test262.ClassicForContinue.Index.restart
#print axioms JsProof.Test262.ClassicForContinue.copies
#print axioms JsProof.Test262.ClassicForContinue.increment
#print axioms JsProof.Test262.ClassicForContinue.read
#print axioms JsProof.Test262.ClassicForContinue.read_at
#print axioms JsProof.Test262.ClassicForContinue.update_order
#print axioms JsProof.Test262.ClassicForContinue.Callback
#print axioms JsProof.Test262.ClassicForContinue.State
#print axioms JsProof.Test262.ClassicForContinue.digits
#print axioms JsProof.Test262.ClassicForContinue.Callback.invoke
#print axioms JsProof.Test262.ClassicForContinue.invokeAll
#print axioms JsProof.Test262.ClassicForContinue.mapping
#print axioms JsProof.Test262.ClassicForContinue.Mapped
#print axioms JsProof.Test262.ClassicForContinue.invoked
#print axioms JsProof.Test262.ClassicForContinue.push
#print axioms JsProof.Test262.ClassicForContinue.save
#print axioms JsProof.Test262.ClassicForContinue.mark
#print axioms JsProof.Test262.ClassicForContinue.pair
#print axioms JsProof.Test262.ClassicForContinue.innerBody
#print axioms JsProof.Test262.ClassicForContinue.inner
#print axioms JsProof.Test262.ClassicForContinue.falls
#print axioms JsProof.Test262.ClassicForContinue.outer_kept
#print axioms JsProof.Test262.ClassicForContinue.Escapes
#print axioms JsProof.Test262.ClassicForContinue.propagates
#print axioms JsProof.Test262.ClassicForContinue.nested
#print axioms JsProof.Test262.ClassicForContinue.escape
#print axioms JsProof.Test262.ClassicForContinue.nested_execution
#print axioms JsProof.Test262.ClassicForContinue.leave_now
#print axioms JsProof.Test262.ClassicForContinue.Mode
#print axioms JsProof.Test262.ClassicForContinue.labels
#print axioms JsProof.Test262.ClassicForContinue.finalize
#print axioms JsProof.Test262.ClassicForContinue.pushed
#print axioms JsProof.Test262.ClassicForContinue.tryBody
#print axioms JsProof.Test262.ClassicForContinue.cleanup_order
#print axioms JsProof.Test262.ClassicForContinue.abrupt_finally
#print axioms JsProof.Test262.ClassicForContinue.odd
#print axioms JsProof.Test262.ClassicForContinue.body
#print axioms JsProof.Test262.ClassicForContinue.clone
#print axioms JsProof.Test262.ClassicForContinue.outerIncrement
#print axioms JsProof.Test262.ClassicForContinue.outer
#print axioms JsProof.Test262.ClassicForContinue.continuing
#print axioms JsProof.Test262.ClassicForContinue.advances
#print axioms JsProof.Test262.ClassicForContinue.decreases
#print axioms JsProof.Test262.ClassicForContinue.complete
#print axioms JsProof.Test262.ClassicForContinue.outcome
#print axioms JsProof.Test262.ClassicForContinue.executed
#print axioms JsProof.Test262.ClassicForContinue.compare
#print axioms JsProof.Test262.ClassicForContinue.compared
#print axioms JsProof.Test262.ClassicForContinue.Trial
#print axioms JsProof.Test262.ClassicForContinue.checkTrial
#print axioms JsProof.Test262.ClassicForContinue.Nested
#print axioms JsProof.Test262.ClassicForContinue.Verified
#print axioms JsProof.Test262.ClassicForContinue.check_trial_iff
#print axioms JsProof.Test262.ClassicForContinue.Program
#print axioms JsProof.Test262.ClassicForContinue.check
#print axioms JsProof.Test262.ClassicForContinue.Observed
#print axioms JsProof.Test262.ClassicForContinue.check_iff
#print axioms JsProof.Test262.ClassicForContinue.piece
#print axioms JsProof.Test262.ClassicForContinue.scan
#print axioms JsProof.Test262.ClassicForContinue.lex
#print axioms JsProof.Test262.ClassicForContinue.binding
#print axioms JsProof.Test262.ClassicForContinue.bump
#print axioms JsProof.Test262.ClassicForContinue.headed
#print axioms JsProof.Test262.ClassicForContinue.pushCode
#print axioms JsProof.Test262.ClassicForContinue.saveCode
#print axioms JsProof.Test262.ClassicForContinue.markCode
#print axioms JsProof.Test262.ClassicForContinue.pairCode
#print axioms JsProof.Test262.ClassicForContinue.resume
#print axioms JsProof.Test262.ClassicForContinue.oddCode
#print axioms JsProof.Test262.ClassicForContinue.conditional
#print axioms JsProof.Test262.ClassicForContinue.filtered
#print axioms JsProof.Test262.ClassicForContinue.ordinary
#print axioms JsProof.Test262.ClassicForContinue.cleanup
#print axioms JsProof.Test262.ClassicForContinue.ordinaryHead
#print axioms JsProof.Test262.ClassicForContinue.bodyHead
#print axioms JsProof.Test262.ClassicForContinue.labelled
#print axioms JsProof.Test262.ClassicForContinue.pairHead
#print axioms JsProof.Test262.ClassicForContinue.literal
#print axioms JsProof.Test262.ClassicForContinue.values
#print axioms JsProof.Test262.ClassicForContinue.assertion
#print axioms JsProof.Test262.ClassicForContinue.trial
#print axioms JsProof.Test262.ClassicForContinue.blocks
#print axioms JsProof.Test262.ClassicForContinue.parse
#print axioms JsProof.Test262.ClassicForContinue.Pass
#print axioms JsProof.Test262.ClassicForContinue.pass_both
#print axioms JsProof.Test262.ClassicForContinue.replay
