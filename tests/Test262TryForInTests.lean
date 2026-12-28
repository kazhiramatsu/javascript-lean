import Test262TryForIn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryForIn.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fixture (body : String) := "var x; var mycars=new Array();" ++
  "mycars[0]='left';mycars[1]='middle';mycars[2]='right';" ++ body

def counted (last : String) := fixture ("var c=0;for(x in mycars){" ++
  "try{c++;break;}finally{" ++ last ++ ";}c+=5;}" ++
  "if(c!==3) throw new Test262Error('wrong');")

theorem all : accepted (counted "continue") = true := by kernel_rfl

theorem stopsEarly : accepted (counted "break") = false := by kernel_rfl

def trigger (needle : String) := fixture ("try{for(x in mycars){if(mycars[x]==='" ++
  needle ++ "')throw 'target';}}catch(e){if(e!=='target')throw new Test262Error('err'+e);}")

theorem first : accepted (trigger "left") = true := by kernel_rfl
theorem absent : accepted (trigger "missing") = false := by kernel_rfl

theorem suppressed : accepted (fixture ("for(x in mycars){try{throw new Test262Error('f');}" ++
    "finally{continue;}}if(x!=='2')throw new Test262Error('bad');")) = false :=
  by kernel_rfl

theorem edits : accepted (fixture "for(x in mycars){try{mycars[0]='x';}finally{break;}}") =
    false := by kernel_rfl

theorem wrongCount : accepted (counted "c+=1") = false := by kernel_rfl
theorem trailing : accepted (counted "continue" ++ "mycars[2]='bad';") = false := by kernel_rfl

end JsProof.Test262.TryForIn.Tests

#print axioms JsProof.Test262.TryForIn.Body
#print axioms JsProof.Test262.TryForIn.Result
#print axioms JsProof.Test262.TryForIn.Result.cons
#print axioms JsProof.Test262.TryForIn.complete
#print axioms JsProof.Test262.TryForIn.Visit
#print axioms JsProof.Test262.TryForIn.from_walk
#print axioms JsProof.Test262.TryForIn.Visit.distinct
#print axioms JsProof.Test262.TryForIn.prefix_keys
#print axioms JsProof.Test262.TryForIn.same_step
#print axioms JsProof.Test262.TryForIn.Visit.complete
#print axioms JsProof.Test262.TryForIn.visit_iff
#print axioms JsProof.Test262.TryForIn.Visit.deterministic
#print axioms JsProof.Test262.TryForIn.Visit.initial_segment
#print axioms JsProof.Test262.TryForIn.Visit.preserve
#print axioms JsProof.Test262.TryForIn.Context
#print axioms JsProof.Test262.TryForIn.indices
#print axioms JsProof.Test262.TryForIn.Context.Valid
#print axioms JsProof.Test262.TryForIn.prepare
#print axioms JsProof.Test262.TryForIn.prepared
#print axioms JsProof.Test262.TryForIn.fetch
#print axioms JsProof.Test262.TryForIn.fetch_read
#print axioms JsProof.Test262.TryForIn.Suite
#print axioms JsProof.Test262.TryForIn.Suite.run
#print axioms JsProof.Test262.TryForIn.assignment
#print axioms JsProof.Test262.TryForIn.triggered
#print axioms JsProof.Test262.TryForIn.Suite.safe
#print axioms JsProof.Test262.TryForIn.Suite.require
#print axioms JsProof.Test262.TryForIn.loop
#print axioms JsProof.Test262.TryForIn.Visited
#print axioms JsProof.Test262.TryForIn.loop_iff
#print axioms JsProof.Test262.TryForIn.safe_loop
#print axioms JsProof.Test262.TryForIn.Command
#print axioms JsProof.Test262.TryForIn.empty
#print axioms JsProof.Test262.TryForIn.Command.run
#print axioms JsProof.Test262.TryForIn.Command.Exec
#print axioms JsProof.Test262.TryForIn.command_iff
#print axioms JsProof.Test262.TryForIn.Command.safe
#print axioms JsProof.Test262.TryForIn.Command.isLoop
#print axioms JsProof.Test262.TryForIn.advance
#print axioms JsProof.Test262.TryForIn.run
#print axioms JsProof.Test262.TryForIn.Statements
#print axioms JsProof.Test262.TryForIn.run_iff
#print axioms JsProof.Test262.TryForIn.Statements.survives
#print axioms JsProof.Test262.TryForIn.Program
#print axioms JsProof.Test262.TryForIn.start
#print axioms JsProof.Test262.TryForIn.check
#print axioms JsProof.Test262.TryForIn.Observed
#print axioms JsProof.Test262.TryForIn.check_iff
#print axioms JsProof.Test262.TryForIn.lex
#print axioms JsProof.Test262.TryForIn.triggering
#print axioms JsProof.Test262.TryForIn.iteration
#print axioms JsProof.Test262.TryForIn.wrapped
#print axioms JsProof.Test262.TryForIn.single
#print axioms JsProof.Test262.TryForIn.commands
#print axioms JsProof.Test262.TryForIn.parse
#print axioms JsProof.Test262.TryForIn.Pass
#print axioms JsProof.Test262.TryForIn.pass_both
#print axioms JsProof.Test262.TryForIn.replay
#print axioms JsProof.Test262.TryForIn.Tests.all
#print axioms JsProof.Test262.TryForIn.Tests.stopsEarly
#print axioms JsProof.Test262.TryForIn.Tests.first
#print axioms JsProof.Test262.TryForIn.Tests.absent
#print axioms JsProof.Test262.TryForIn.Tests.suppressed
#print axioms JsProof.Test262.TryForIn.Tests.edits
#print axioms JsProof.Test262.TryForIn.Tests.wrongCount
#print axioms JsProof.Test262.TryForIn.Tests.trailing
