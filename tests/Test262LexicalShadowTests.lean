import Test262LexicalShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalShadow.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def body (expected : String) :=
  "let x='X';let y='Y';for(let x='A',i=0;i<1;i++){" ++
  "let y='B';assert.sameValue(x,'A');assert.sameValue(y,'B');}" ++
  "assert.sameValue(x,'X');assert.sameValue(y,'" ++ expected ++ "');"

theorem recovered : accepted (body "Y") = true := by kernel_rfl
theorem lost_outer : accepted (body "B") = false := by kernel_rfl
def inner (value : String) :=
  "const z=8;{const z=9;}assert.sameValue(z,8);" ++
  "if(true){const z=7;assert.sameValue(z," ++ value ++ ");}"

theorem new_binding : accepted (inner "7") = true := by kernel_rfl
theorem old_binding : accepted (inner "9") = false := by kernel_rfl
theorem outer : accepted (inner "8") = false := by kernel_rfl

def simple (value : String) :=
  "let x;let y=1;{let y;let x=9;}assert.sameValue(x,undefined);" ++
  "assert.sameValue(y,1);if(true){let y;assert.sameValue(y," ++ value ++ ");}"

theorem no_initializer : accepted (simple "undefined") = true := by kernel_rfl
theorem shadows_y : accepted (simple "1") = false := by kernel_rfl
theorem extra : accepted (simple "undefined" ++ "void 0;") = false := by kernel_rfl

def fixed (space : String) :=
  "const x=3;const y=4;var i=0;for(const x=5;i<1;i" ++ space ++
  "++){const y=6;assert.sameValue(x,5);assert.sameValue(y,6);}" ++
  "assert.sameValue(x,3);assert.sameValue(y,4);"

theorem external : accepted (fixed " ") = true := by kernel_rfl
theorem restricted : accepted (fixed "/*\n*/") = false := by kernel_rfl

end JsProof.Test262.LexicalShadow.Tests

#print axioms JsProof.Test262.LexicalShadow.Lane
#print axioms JsProof.Test262.LexicalShadow.Lane.enter
#print axioms JsProof.Test262.LexicalShadow.reenter
#print axioms JsProof.Test262.LexicalShadow.read
#print axioms JsProof.Test262.LexicalShadow.current
#print axioms JsProof.Test262.LexicalShadow.outer
#print axioms JsProof.Test262.LexicalShadow.hidden
#print axioms JsProof.Test262.LexicalShadow.retained
#print axioms JsProof.Test262.LexicalShadow.replaced
#print axioms JsProof.Test262.LexicalShadow.restored
#print axioms JsProof.Test262.LexicalShadow.accepted
#print axioms JsProof.Test262.LexicalShadow.accepted_iff
#print axioms JsProof.Test262.LexicalShadow.Two
#print axioms JsProof.Test262.LexicalShadow.compare
#print axioms JsProof.Test262.LexicalShadow.compare_iff
#print axioms JsProof.Test262.LexicalShadow.Plan
#print axioms JsProof.Test262.LexicalShadow.State
#print axioms JsProof.Test262.LexicalShadow.start
#print axioms JsProof.Test262.LexicalShadow.copy
#print axioms JsProof.Test262.LexicalShadow.visit
#print axioms JsProof.Test262.LexicalShadow.bump
#print axioms JsProof.Test262.LexicalShadow.test
#print axioms JsProof.Test262.LexicalShadow.runBody
#print axioms JsProof.Test262.LexicalShadow.loop
#print axioms JsProof.Test262.LexicalShadow.entry
#print axioms JsProof.Test262.LexicalShadow.saved
#print axioms JsProof.Test262.LexicalShadow.updated
#print axioms JsProof.Test262.LexicalShadow.global
#print axioms JsProof.Test262.LexicalShadow.copy_rule
#print axioms JsProof.Test262.LexicalShadow.addresses
#print axioms JsProof.Test262.LexicalShadow.counter_write
#print axioms JsProof.Test262.LexicalShadow.initial_test
#print axioms JsProof.Test262.LexicalShadow.last_test
#print axioms JsProof.Test262.LexicalShadow.completed
#print axioms JsProof.Test262.LexicalShadow.aborted
#print axioms JsProof.Test262.LexicalShadow.checkLoop
#print axioms JsProof.Test262.LexicalShadow.inside
#print axioms JsProof.Test262.LexicalShadow.outside
#print axioms JsProof.Test262.LexicalShadow.Finished
#print axioms JsProof.Test262.LexicalShadow.checkLoop_iff
#print axioms JsProof.Test262.LexicalShadow.restored_values
#print axioms JsProof.Test262.LexicalShadow.Blocks
#print axioms JsProof.Test262.LexicalShadow.Blocks.old
#print axioms JsProof.Test262.LexicalShadow.Blocks.newCell
#print axioms JsProof.Test262.LexicalShadow.positive
#print axioms JsProof.Test262.LexicalShadow.branch
#print axioms JsProof.Test262.LexicalShadow.checkExtra
#print axioms JsProof.Test262.LexicalShadow.checkBlocks
#print axioms JsProof.Test262.LexicalShadow.extra_iff
#print axioms JsProof.Test262.LexicalShadow.branch_taken
#print axioms JsProof.Test262.LexicalShadow.BlocksDone
#print axioms JsProof.Test262.LexicalShadow.checkBlocks_iff
#print axioms JsProof.Test262.LexicalShadow.Program
#print axioms JsProof.Test262.LexicalShadow.check
#print axioms JsProof.Test262.LexicalShadow.Observed
#print axioms JsProof.Test262.LexicalShadow.check_iff
#print axioms JsProof.Test262.LexicalShadow.lex
#print axioms JsProof.Test262.LexicalShadow.literal
#print axioms JsProof.Test262.LexicalShadow.binding
#print axioms JsProof.Test262.LexicalShadow.declaration
#print axioms JsProof.Test262.LexicalShadow.assertion
#print axioms JsProof.Test262.LexicalShadow.two
#print axioms JsProof.Test262.LexicalShadow.readLoop
#print axioms JsProof.Test262.LexicalShadow.condition
#print axioms JsProof.Test262.LexicalShadow.single
#print axioms JsProof.Test262.LexicalShadow.dual
#print axioms JsProof.Test262.LexicalShadow.parse
#print axioms JsProof.Test262.LexicalShadow.Pass
#print axioms JsProof.Test262.LexicalShadow.pass_both
#print axioms JsProof.Test262.LexicalShadow.replay
#print axioms JsProof.Test262.LexicalShadow.Tests.recovered
#print axioms JsProof.Test262.LexicalShadow.Tests.lost_outer
#print axioms JsProof.Test262.LexicalShadow.Tests.new_binding
#print axioms JsProof.Test262.LexicalShadow.Tests.old_binding
#print axioms JsProof.Test262.LexicalShadow.Tests.outer
#print axioms JsProof.Test262.LexicalShadow.Tests.no_initializer
#print axioms JsProof.Test262.LexicalShadow.Tests.shadows_y
#print axioms JsProof.Test262.LexicalShadow.Tests.extra
#print axioms JsProof.Test262.LexicalShadow.Tests.external
#print axioms JsProof.Test262.LexicalShadow.Tests.restricted
