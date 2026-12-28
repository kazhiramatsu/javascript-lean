import Test262JumpLine
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpLine.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def phrase (line name : String) :=
  "FOR" ++ name ++ ":for(var i=1;i<2;i++){LABEL" ++ name ++ ":do{break" ++ line ++ "FOR" ++
  name ++ ";}while(0);}assert.sameValue(i,2,'jump');"

def group (middle : String) :=
  phrase "\n" "1" ++ phrase "\r" "2" ++ phrase "\u2028" "3" ++ phrase middle "4"

example : accepted (group "\u2029") = true := by kernel_rfl
example : accepted (group " ") = false := by kernel_rfl
def paired (line name : String) :=
  "FOR" ++ name ++ ":for(var i=1;i<2;i++){FOR" ++ name ++ "NESTED:for(var j=1;j<2;j++){continue" ++
  line ++ "FOR" ++ name ++ ";}while(0);}assert.sameValue(j,2,'continue');"

def repeated (gap : String) :=
  paired gap "1" ++ paired gap "2" ++ paired gap "3" ++ paired gap "4"

example : accepted (repeated "/*\n*/") = true := by kernel_rfl
example : accepted (repeated "/* inline */") = false := by kernel_rfl
example : accepted (group "\n" ++ ";") = false := by kernel_rfl
example : accepted (group "/*\u2028*/") = true := by kernel_rfl
example : accepted (phrase "\n" "1") = false := by kernel_rfl
example : accepted (group ";\n") = false := by kernel_rfl
example : run true .one false {} = some (.normal (some .undef),⟨2,some 1,0⟩) := by kernel_rfl
example : run false .two false {} = some (.normal (some .undef),⟨1,none,0⟩) := by kernel_rfl
example : run true .three true {} = some (.normal (some .undef),⟨2,some 2,0⟩) := by kernel_rfl

end JsProof.Test262.JumpLine.Tests

#print axioms JsProof.Test262.JumpLine.Site
#print axioms JsProof.Test262.JumpLine.Site.suffix
#print axioms JsProof.Test262.JumpLine.Site.outer
#print axioms JsProof.Test262.JumpLine.Site.inner
#print axioms JsProof.Test262.JumpLine.distinct
#print axioms JsProof.Test262.JumpLine.State
#print axioms JsProof.Test262.JumpLine.Action
#print axioms JsProof.Test262.JumpLine.Outcome
#print axioms JsProof.Test262.JumpLine.transfer
#print axioms JsProof.Test262.JumpLine.thenDo
#print axioms JsProof.Test262.JumpLine.unreachable
#print axioms JsProof.Test262.JumpLine.abrupt
#print axioms JsProof.Test262.JumpLine.jump
#print axioms JsProof.Test262.JumpLine.inserted
#print axioms JsProof.Test262.JumpLine.same_line
#print axioms JsProof.Test262.JumpLine.zero
#print axioms JsProof.Test262.JumpLine.deadWhile
#print axioms JsProof.Test262.JumpLine.zero_pre
#print axioms JsProof.Test262.JumpLine.readIndex
#print axioms JsProof.Test262.JumpLine.writeIndex
#print axioms JsProof.Test262.JumpLine.forLoop
#print axioms JsProof.Test262.JumpLine.counted
#print axioms JsProof.Test262.JumpLine.nested
#print axioms JsProof.Test262.JumpLine.run
#print axioms JsProof.Test262.JumpLine.current
#print axioms JsProof.Test262.JumpLine.finalState
#print axioms JsProof.Test262.JumpLine.inner_newline
#print axioms JsProof.Test262.JumpLine.inner_inline
#print axioms JsProof.Test262.JumpLine.execution
#print axioms JsProof.Test262.JumpLine.observed_counter
#print axioms JsProof.Test262.JumpLine.separated
#print axioms JsProof.Test262.JumpLine.Job
#print axioms JsProof.Test262.JumpLine.Program
#print axioms JsProof.Test262.JumpLine.agrees
#print axioms JsProof.Test262.JumpLine.row
#print axioms JsProof.Test262.JumpLine.sample
#print axioms JsProof.Test262.JumpLine.one
#print axioms JsProof.Test262.JumpLine.series
#print axioms JsProof.Test262.JumpLine.History
#print axioms JsProof.Test262.JumpLine.series_iff
#print axioms JsProof.Test262.JumpLine.History.no_reads
#print axioms JsProof.Test262.JumpLine.check
#print axioms JsProof.Test262.JumpLine.Observed
#print axioms JsProof.Test262.JumpLine.check_iff
#print axioms JsProof.Test262.JumpLine.lex
#print axioms JsProof.Test262.JumpLine.countedHead
#print axioms JsProof.Test262.JumpLine.target
#print axioms JsProof.Test262.JumpLine.target_line
#print axioms JsProof.Test262.JumpLine.readJob
#print axioms JsProof.Test262.JumpLine.parseAll
#print axioms JsProof.Test262.JumpLine.parse
#print axioms JsProof.Test262.JumpLine.Pass
#print axioms JsProof.Test262.JumpLine.pass_both
#print axioms JsProof.Test262.JumpLine.replay
