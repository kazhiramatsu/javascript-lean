import Test262AtomicLockFree
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicLockFree.Tests


def test (p : Profile) (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some ast => checkAs p ast

def ask (a : String) := "Atomics.isLockFree(" ++ a ++ ")"
def eq (l r : String) := "assert.sameValue(" ++ l ++ "," ++ r ++ ",'comparison');"
def fixture (a b : String) (ret := "return") :=
  eq (ask a) b ++ "function hide(k,x){if(k){" ++ ret ++ " hide(k-3,x)+x;}return 0;}"

def stored (n : String) :=
  let x := "isLockFree" ++ n
  "{" ++ (if n == "4" then "let " else "") ++ x ++ "=" ++ ask n ++ ";" ++
  eq ("typeof " ++ x) "'boolean'" ++
  (if n == "4" then eq x "true" else eq (ask n) x) ++ "};"

def reuse (old : String) :=
  "var isLockFree1;var isLockFree2;var isLockFree8;" ++
  stored "1" ++ stored "2" ++ stored "4" ++ stored "8" ++
  "{for(let i=0;i<12;i++){if(![1,2,4,8].includes(i)){" ++ eq (ask "i") "false" ++
  "}}};" ++ eq (ask "8") old

def bytesLabel (x := "observed") :=
  let call := ask "TA.BYTES_PER_ELEMENT"
  "testWithBigIntTypedArrayConstructors(function(TA){var observed=" ++ call ++ ";" ++
  eq call x ++ "},null,['passthrough']);"

example : test .corners (fixture "hide(3,3.14)" "false") = true := by kernel_rfl
example : test .corners (fixture "hide(3,Number.NaN)" "false") = true := by kernel_rfl
example : test .corners (fixture "hide(3,-1)" "false") = true := by kernel_rfl
example : test .corners (fixture "2.9" (ask "2")) = true := by kernel_rfl
example : test .corners (fixture "2.1" "true") = false := by kernel_rfl
example : test .corners (fixture "4.5" "true") = true := by kernel_rfl
example : test .corners (fixture "1" (ask "{valueOf:()=>1}")) = true := by kernel_rfl
example : test .corners (fixture "1" (ask "{toString:()=>'1'}")) = true := by kernel_rfl
example : test .corners (fixture "1" (ask "{toString:()=>'2'}")) = false := by kernel_rfl
example : test .corners (fixture "1" (ask "{toString:()\n=>'1'}")) = false := by kernel_rfl
example : test .corners (fixture "1" "true") = false := by kernel_rfl
example : test .corners (fixture "8" (ask "8")) = false := by kernel_rfl
example : test .corners (fixture "8" "false") = false := by kernel_rfl
example : test .corners (fixture "hide(3,0)" "false" "return\n") = false := by kernel_rfl
example : test .corners (fixture "hide(0,0)" "false") = false := by kernel_rfl
example : test .stable (reuse "isLockFree8") = true := by kernel_rfl
example : test .stable (reuse "isLockFree1") = false := by kernel_rfl
example : test .stable (reuse "isLockFree4") = false := by kernel_rfl
example : test .big (bytesLabel "observed") = true := by kernel_rfl
example : test .big (bytesLabel "true") = false := by kernel_rfl
example : test .big (bytesLabel "observed" ++ "other();") = false := by kernel_rfl
example : test .corners (bytesLabel "observed") = false := by kernel_rfl
example : test .stable (fixture "4" "true") = false := by kernel_rfl
example : (lex "2.3foo").isOk = false := by kernel_rfl
example : (lex "00.2").isOk = false := by kernel_rfl
example : (lex "2.").isOk = false := by kernel_rfl


end JsProof.Test262.AtomicLockFree.Tests

#print axioms JsProof.Test262.AtomicLockFree.Field
#print axioms JsProof.Test262.AtomicLockFree.Agent
#print axioms JsProof.Test262.AtomicLockFree.Answer
#print axioms JsProof.Test262.AtomicLockFree.Answer.atAgent
#print axioms JsProof.Test262.AtomicLockFree.lookup
#print axioms JsProof.Test262.AtomicLockFree.answer
#print axioms JsProof.Test262.AtomicLockFree.Answer.complete
#print axioms JsProof.Test262.AtomicLockFree.answer_same
#print axioms JsProof.Test262.AtomicLockFree.same_size
#print axioms JsProof.Test262.AtomicLockFree.size4
#print axioms JsProof.Test262.AtomicLockFree.size8
#print axioms JsProof.Test262.AtomicLockFree.changed8
#print axioms JsProof.Test262.AtomicLockFree.supported
#print axioms JsProof.Test262.AtomicLockFree.Numeric
#print axioms JsProof.Test262.AtomicLockFree.Numeric.eval
#print axioms JsProof.Test262.AtomicLockFree.hide
#print axioms JsProof.Test262.AtomicLockFree.Hidden
#print axioms JsProof.Test262.AtomicLockFree.hide_iff
#print axioms JsProof.Test262.AtomicLockFree.hide_three
#print axioms JsProof.Test262.AtomicLockFree.Method
#print axioms JsProof.Test262.AtomicLockFree.Method.raw
#print axioms JsProof.Test262.AtomicLockFree.Method.key
#print axioms JsProof.Test262.AtomicLockFree.Method.realm
#print axioms JsProof.Test262.AtomicLockFree.Method.ops
#print axioms JsProof.Test262.AtomicLockFree.Method.asPrimitive
#print axioms JsProof.Test262.AtomicLockFree.Method.events
#print axioms JsProof.Test262.AtomicLockFree.Method.called
#print axioms JsProof.Test262.AtomicLockFree.Method.asNumber
#print axioms JsProof.Test262.AtomicLockFree.Method.first
#print axioms JsProof.Test262.AtomicLockFree.Method.second
#print axioms JsProof.Test262.AtomicLockFree.Input
#print axioms JsProof.Test262.AtomicLockFree.Input.value
#print axioms JsProof.Test262.AtomicLockFree.Input.width_property
#print axioms JsProof.Test262.AtomicLockFree.Slot
#print axioms JsProof.Test262.AtomicLockFree.Expr
#print axioms JsProof.Test262.AtomicLockFree.Command
#print axioms JsProof.Test262.AtomicLockFree.Symbolic
#print axioms JsProof.Test262.AtomicLockFree.Symbolic.actual
#print axioms JsProof.Test262.AtomicLockFree.Symbolic.complete
#print axioms JsProof.Test262.AtomicLockFree.State
#print axioms JsProof.Test262.AtomicLockFree.State.set
#print axioms JsProof.Test262.AtomicLockFree.State.here
#print axioms JsProof.Test262.AtomicLockFree.State.away
#print axioms JsProof.Test262.AtomicLockFree.query
#print axioms JsProof.Test262.AtomicLockFree.queried
#print axioms JsProof.Test262.AtomicLockFree.evaluate
#print axioms JsProof.Test262.AtomicLockFree.Comparison
#print axioms JsProof.Test262.AtomicLockFree.Comparison.equal
#print axioms JsProof.Test262.AtomicLockFree.Comparison.holds
#print axioms JsProof.Test262.AtomicLockFree.Comparison.valid
#print axioms JsProof.Test262.AtomicLockFree.execute
#print axioms JsProof.Test262.AtomicLockFree.Executed
#print axioms JsProof.Test262.AtomicLockFree.executed_iff
#print axioms JsProof.Test262.AtomicLockFree.Executed.unique
#print axioms JsProof.Test262.AtomicLockFree.Profile
#print axioms JsProof.Test262.AtomicLockFree.Profile.fixed8
#print axioms JsProof.Test262.AtomicLockFree.Program
#print axioms JsProof.Test262.AtomicLockFree.numeric
#print axioms JsProof.Test262.AtomicLockFree.includes
#print axioms JsProof.Test262.AtomicLockFree.indices
#print axioms JsProof.Test262.AtomicLockFree.iteration
#print axioms JsProof.Test262.AtomicLockFree.selected
#print axioms JsProof.Test262.AtomicLockFree.all_iterations
#print axioms JsProof.Test262.AtomicLockFree.exit_for
#print axioms JsProof.Test262.AtomicLockFree.no_field
#print axioms JsProof.Test262.AtomicLockFree.widthCommands
#print axioms JsProof.Test262.AtomicLockFree.bigCode
#print axioms JsProof.Test262.AtomicLockFree.bigProbe
#print axioms JsProof.Test262.AtomicLockFree.widths
#print axioms JsProof.Test262.AtomicLockFree.need_stability
#print axioms JsProof.Test262.AtomicLockFree.run
#print axioms JsProof.Test262.AtomicLockFree.Checked
#print axioms JsProof.Test262.AtomicLockFree.Runs
#print axioms JsProof.Test262.AtomicLockFree.run_iff
#print axioms JsProof.Test262.AtomicLockFree.fraction
#print axioms JsProof.Test262.AtomicLockFree.decimal
#print axioms JsProof.Test262.AtomicLockFree.part
#print axioms JsProof.Test262.AtomicLockFree.lex
#print axioms JsProof.Test262.AtomicLockFree.scanned
#print axioms JsProof.Test262.AtomicLockFree.noBreak
#print axioms JsProof.Test262.AtomicLockFree.number
#print axioms JsProof.Test262.AtomicLockFree.object
#print axioms JsProof.Test262.AtomicLockFree.argument
#print axioms JsProof.Test262.AtomicLockFree.start
#print axioms JsProof.Test262.AtomicLockFree.same
#print axioms JsProof.Test262.AtomicLockFree.operand
#print axioms JsProof.Test262.AtomicLockFree.message
#print axioms JsProof.Test262.AtomicLockFree.returning
#print axioms JsProof.Test262.AtomicLockFree.helper
#print axioms JsProof.Test262.AtomicLockFree.width
#print axioms JsProof.Test262.AtomicLockFree.big
#print axioms JsProof.Test262.AtomicLockFree.previous
#print axioms JsProof.Test262.AtomicLockFree.expected
#print axioms JsProof.Test262.AtomicLockFree.instruction
#print axioms JsProof.Test262.AtomicLockFree.many
#print axioms JsProof.Test262.AtomicLockFree.corners
#print axioms JsProof.Test262.AtomicLockFree.capture
#print axioms JsProof.Test262.AtomicLockFree.loop
#print axioms JsProof.Test262.AtomicLockFree.stable
#print axioms JsProof.Test262.AtomicLockFree.readProgram
#print axioms JsProof.Test262.AtomicLockFree.parse
#print axioms JsProof.Test262.AtomicLockFree.consumed
#print axioms JsProof.Test262.AtomicLockFree.succeeds
#print axioms JsProof.Test262.AtomicLockFree.check
#print axioms JsProof.Test262.AtomicLockFree.Effects
#print axioms JsProof.Test262.AtomicLockFree.succeeds_iff
#print axioms JsProof.Test262.AtomicLockFree.check_iff
#print axioms JsProof.Test262.AtomicLockFree.Pass
#print axioms JsProof.Test262.AtomicLockFree.pass_both
#print axioms JsProof.Test262.AtomicLockFree.pass_sloppy
#print axioms JsProof.Test262.AtomicLockFree.pass_strict
#print axioms JsProof.Test262.AtomicLockFree.replay
#print axioms JsProof.Test262.AtomicLockFree.checkAs
#print axioms JsProof.Test262.AtomicLockFree.PassAs
#print axioms JsProof.Test262.AtomicLockFree.pass_as
#print axioms JsProof.Test262.AtomicLockFree.PassAs.observes
#print axioms JsProof.Test262.AtomicLockFree.Answer.witness
#print axioms JsProof.Test262.AtomicLockFree.Answer.different
#print axioms JsProof.Test262.AtomicLockFree.Comparison.mismatch
