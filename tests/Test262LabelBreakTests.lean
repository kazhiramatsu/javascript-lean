import Test262LabelBreak
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LabelBreak.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def exampleBody (jump want : String) :=
  "var object={p1:3,p2:9};var result=4;lbl:for(var i in object){result+=object[i];" ++
    jump ++ "}if(!(result===" ++ want ++ ")){throw new Test262Error('sum');}"

example : accepted (exampleBody "break lbl;" "7") = true := by kernel_rfl
example : accepted (exampleBody "break lbl;" "16") = false := by kernel_rfl
example : accepted (exampleBody "break other;" "7") = false := by kernel_rfl
example : accepted (exampleBody "break\nlbl;" "7") = false := by kernel_rfl
example : accepted (exampleBody "break /*\n*/ lbl;" "7") = false := by kernel_rfl
example : accepted (exampleBody "continue lbl;" "7") = false := by kernel_rfl
example : accepted (exampleBody "" "7") = false := by kernel_rfl
example : accepted (exampleBody "break lbl; result++;" "7") = false := by kernel_rfl
example : accepted (exampleBody "break lbl;" "7" ++ ";") = false := by kernel_rfl
example : check ⟨2^53,0,1,2^53⟩ = false := by kernel_rfl

end JsProof.Test262.LabelBreak.Tests

#print axioms JsProof.Test262.LabelBreak.first
#print axioms JsProof.Test262.LabelBreak.no_later
#print axioms JsProof.Test262.LabelBreak.loop
#print axioms JsProof.Test262.LabelBreak.labelled
#print axioms JsProof.Test262.LabelBreak.Program
#print axioms JsProof.Test262.LabelBreak.key₁
#print axioms JsProof.Test262.LabelBreak.key₂
#print axioms JsProof.Test262.LabelBreak.world
#print axioms JsProof.Test262.LabelBreak.walk
#print axioms JsProof.Test262.LabelBreak.fetch
#print axioms JsProof.Test262.LabelBreak.read_left
#print axioms JsProof.Test262.LabelBreak.State
#print axioms JsProof.Test262.LabelBreak.before
#print axioms JsProof.Test262.LabelBreak.after
#print axioms JsProof.Test262.LabelBreak.valid
#print axioms JsProof.Test262.LabelBreak.body
#print axioms JsProof.Test262.LabelBreak.first_break
#print axioms JsProof.Test262.LabelBreak.add_units
#print axioms JsProof.Test262.LabelBreak.Outcome
#print axioms JsProof.Test262.LabelBreak.execute
#print axioms JsProof.Test262.LabelBreak.exactly_one
#print axioms JsProof.Test262.LabelBreak.passes
#print axioms JsProof.Test262.LabelBreak.verify
#print axioms JsProof.Test262.LabelBreak.scriptRun
#print axioms JsProof.Test262.LabelBreak.script_iff
#print axioms JsProof.Test262.LabelBreak.check
#print axioms JsProof.Test262.LabelBreak.Observed
#print axioms JsProof.Test262.LabelBreak.check_iff
#print axioms JsProof.Test262.LabelBreak.lex
#print axioms JsProof.Test262.LabelBreak.parse
#print axioms JsProof.Test262.LabelBreak.Pass
#print axioms JsProof.Test262.LabelBreak.pass_both
#print axioms JsProof.Test262.LabelBreak.replay
