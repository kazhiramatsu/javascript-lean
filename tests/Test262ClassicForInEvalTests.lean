import Test262ClassicForInEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForInEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def init := "var arr,i;arr=[0,2,0,2,0];i=0;"

def statement (code : String) :=
  "try{for(eval('" ++ code ++ "');1;){break;};}catch(e){throw new Test262Error('fail');}"

example : accepted (init ++ statement "i in arr" ++ statement "var i=4 in arr") = true :=
  by kernel_rfl

example : accepted (init ++ statement "5 in arr") = false := by kernel_rfl

example : accepted init = false := by kernel_rfl
example : accepted (init ++ statement "1 in arr" ++ ";") = false := by kernel_rfl
example : accepted (init ++ statement "1 in arr; i=1") = false := by kernel_rfl
example : accepted (init ++ statement "2 in prototype") = false := by kernel_rfl
example : accepted (init ++ statement "var i=0 in arr" ++ statement "i in arr") = false :=
  by kernel_rfl
example : result false (.num 3) [.declare 0,.literal 1] = .bool true := by rfl
example : result true (.num 3) [.declare 0,.literal 1] = .num 3 := by rfl
example : (after false (.num 1) (.declare 0)).completion = .undef := by rfl
example : (after false (.num 1) .binding).completion = .bool true := by rfl
example : (stop (.num 2)).statement = (.normal (some .undef),.num 2) := by rfl


end JsProof.Test262.ClassicForInEval.Tests

#print axioms JsProof.Test262.ClassicForInEval.number
#print axioms JsProof.Test262.ClassicForInEval.entries
#print axioms JsProof.Test262.ClassicForInEval.create
#print axioms JsProof.Test262.ClassicForInEval.contains
#print axioms JsProof.Test262.ClassicForInEval.Present
#print axioms JsProof.Test262.ClassicForInEval.contains_iff
#print axioms JsProof.Test262.ClassicForInEval.Present.independent
#print axioms JsProof.Test262.ClassicForInEval.Query
#print axioms JsProof.Test262.ClassicForInEval.index
#print axioms JsProof.Test262.ClassicForInEval.Outcome
#print axioms JsProof.Test262.ClassicForInEval.after
#print axioms JsProof.Test262.ClassicForInEval.declared
#print axioms JsProof.Test262.ClassicForInEval.eval
#print axioms JsProof.Test262.ClassicForInEval.Evaluation
#print axioms JsProof.Test262.ClassicForInEval.eval_iff
#print axioms JsProof.Test262.ClassicForInEval.loop
#print axioms JsProof.Test262.ClassicForInEval.stop
#print axioms JsProof.Test262.ClassicForInEval.breaks
#print axioms JsProof.Test262.ClassicForInEval.Crossed
#print axioms JsProof.Test262.ClassicForInEval.Sequence
#print axioms JsProof.Test262.ClassicForInEval.visit
#print axioms JsProof.Test262.ClassicForInEval.visit_iff
#print axioms JsProof.Test262.ClassicForInEval.Sequence.strict
#print axioms JsProof.Test262.ClassicForInEval.Sequence.independent
#print axioms JsProof.Test262.ClassicForInEval.Program
#print axioms JsProof.Test262.ClassicForInEval.lex
#print axioms JsProof.Test262.ClassicForInEval.prefixVars
#print axioms JsProof.Test262.ClassicForInEval.operand
#print axioms JsProof.Test262.ClassicForInEval.inner
#print axioms JsProof.Test262.ClassicForInEval.capsule
#print axioms JsProof.Test262.ClassicForInEval.actions
#print axioms JsProof.Test262.ClassicForInEval.parse
#print axioms JsProof.Test262.ClassicForInEval.Decoded
#print axioms JsProof.Test262.ClassicForInEval.detailed
#print axioms JsProof.Test262.ClassicForInEval.Source
#print axioms JsProof.Test262.ClassicForInEval.complete
#print axioms JsProof.Test262.ClassicForInEval.result
#print axioms JsProof.Test262.ClassicForInEval.Sequence.outcome
#print axioms JsProof.Test262.ClassicForInEval.run
#print axioms JsProof.Test262.ClassicForInEval.check
#print axioms JsProof.Test262.ClassicForInEval.Observed
#print axioms JsProof.Test262.ClassicForInEval.one_iff
#print axioms JsProof.Test262.ClassicForInEval.check_iff
#print axioms JsProof.Test262.ClassicForInEval.Pass
#print axioms JsProof.Test262.ClassicForInEval.pass_both
#print axioms JsProof.Test262.ClassicForInEval.replay
#print axioms JsProof.Test262.ClassicForInEval.writes
#print axioms JsProof.Test262.ClassicForInEval.sloppy_result
#print axioms JsProof.Test262.ClassicForInEval.visible_assignment
#print axioms JsProof.Test262.ClassicForInEval.strict_preserves
