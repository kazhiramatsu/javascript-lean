import Test262SwitchMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.SwitchMatch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def assertCall (arg expected : String) :=
  "if(!(SwitchTest(" ++ arg ++ ")===" ++ expected ++ ")){throw new Test262Error('bad'+SwitchTest(" ++ arg ++ "));}"

def boxes (after : String) :=
  "var x=new Number(7);function SwitchTest(value){var result=1;switch(value){" ++
  "case new Number(7):result+=2;break;default:result+=3;break;" ++
  "case x:result+=9;break;}return result;}" ++ assertCall "7" "4" ++ assertCall "x" after

example : accepted (boxes "10") = true := by kernel_rfl
example : accepted (boxes "3") = false := by kernel_rfl

def conditions (expr : String) :=
  "function SwitchTest(value){var result=0;switch(value){" ++
  "case " ++ expr ++ ":result+=17;break;default:result+=5;break;" ++
  "case isNaN:result+=8;}return result;}var n=Number(false);" ++
  assertCall "isNaN" "8" ++ assertCall "true" "5" ++ assertCall "false" "17" ++
  assertCall "parseInt" "5" ++ assertCall "n" "5"

example : accepted (conditions "isNaN(value)") = true := by kernel_rfl
example : accepted (conditions "isNaN") = false := by kernel_rfl
example : accepted (conditions "isNaN(n)") = false := by kernel_rfl
example : accepted (conditions "isNaN(value)" ++ "x=2;") = false := by kernel_rfl
example : accepted (boxes "10" ++ "if(false){}") = false := by kernel_rfl

def nested (wanted : String) :=
  "function SwitchTest(value){var result=1;switch(value){case 6:switch(value){" ++
  "default:result+=1;break;case 6:result+=4;break;}result*=3;break;result=27;" ++
  "default:result+=8;}return result;}var x=SwitchTest(6);if(x!==" ++ wanted ++
  ")throw new Test262Error('bad'+SwitchTest(6));"

example : accepted (nested "15") = true := by kernel_rfl
example : accepted (nested "27") = false := by kernel_rfl
example : accepted (nested "5") = false := by kernel_rfl

def specials (wanted : String) :=
  "function SwitchTest(value){var result=0;switch(value){" ++
  "case NaN:result+=2;break;default:result+=3;break;case 2+3:result+=4;break;" ++
  "case 5:result+=5;}return result;}" ++ assertCall "NaN" wanted ++ assertCall "5" "4"

example : accepted (specials "3") = true := by kernel_rfl
example : accepted (specials "2") = false := by kernel_rfl


end JsProof.Test262.SwitchMatch.Tests

#print axioms JsProof.Test262.SwitchMatch.V
#print axioms JsProof.Test262.SwitchMatch.numeric
#print axioms JsProof.Test262.SwitchMatch.booleanNumber
#print axioms JsProof.Test262.SwitchMatch.boolean_zero
#print axioms JsProof.Test262.SwitchMatch.object_eq
#print axioms JsProof.Test262.SwitchMatch.nan_misses
#print axioms JsProof.Test262.SwitchMatch.zero_sign
#print axioms JsProof.Test262.SwitchMatch.flagMatch
#print axioms JsProof.Test262.SwitchMatch.Answer
#print axioms JsProof.Test262.SwitchMatch.flag_iff
#print axioms JsProof.Test262.SwitchMatch.State
#print axioms JsProof.Test262.SwitchMatch.State.fresh
#print axioms JsProof.Test262.SwitchMatch.State.alloc
#print axioms JsProof.Test262.SwitchMatch.new_identity
#print axioms JsProof.Test262.SwitchMatch.different_boxes
#print axioms JsProof.Test262.SwitchMatch.initial
#print axioms JsProof.Test262.SwitchMatch.Term
#print axioms JsProof.Test262.SwitchMatch.Term.eval
#print axioms JsProof.Test262.SwitchMatch.sum_exact
#print axioms JsProof.Test262.SwitchMatch.Key
#print axioms JsProof.Test262.SwitchMatch.selector
#print axioms JsProof.Test262.SwitchMatch.predicate_selected
#print axioms JsProof.Test262.SwitchMatch.Simple
#print axioms JsProof.Test262.SwitchMatch.Body
#print axioms JsProof.Test262.SwitchMatch.Clause
#print axioms JsProof.Test262.SwitchMatch.execute
#print axioms JsProof.Test262.SwitchMatch.proceed
#print axioms JsProof.Test262.SwitchMatch.body
#print axioms JsProof.Test262.SwitchMatch.nested_iff
#print axioms JsProof.Test262.SwitchMatch.nested_break
#print axioms JsProof.Test262.SwitchMatch.Frame
#print axioms JsProof.Test262.SwitchMatch.Frame.refl
#print axioms JsProof.Test262.SwitchMatch.Frame.trans
#print axioms JsProof.Test262.SwitchMatch.Frame.misses
#print axioms JsProof.Test262.SwitchMatch.selector_frame
#print axioms JsProof.Test262.SwitchMatch.selected_frame
#print axioms JsProof.Test262.SwitchMatch.Keeps
#print axioms JsProof.Test262.SwitchMatch.keeps_execute
#print axioms JsProof.Test262.SwitchMatch.run_frame
#print axioms JsProof.Test262.SwitchMatch.keeps_body
#print axioms JsProof.Test262.SwitchMatch.Function
#print axioms JsProof.Test262.SwitchMatch.Function.start
#print axioms JsProof.Test262.SwitchMatch.Function.invoke
#print axioms JsProof.Test262.SwitchMatch.Called
#print axioms JsProof.Test262.SwitchMatch.invoke_iff
#print axioms JsProof.Test262.SwitchMatch.Called.exact
#print axioms JsProof.Test262.SwitchMatch.Probe
#print axioms JsProof.Test262.SwitchMatch.Run
#print axioms JsProof.Test262.SwitchMatch.Probe.record
#print axioms JsProof.Test262.SwitchMatch.Probe.observed
#print axioms JsProof.Test262.SwitchMatch.Probe.step
#print axioms JsProof.Test262.SwitchMatch.operand
#print axioms JsProof.Test262.SwitchMatch.Verified
#print axioms JsProof.Test262.SwitchMatch.step_iff
#print axioms JsProof.Test262.SwitchMatch.run
#print axioms JsProof.Test262.SwitchMatch.Trace
#print axioms JsProof.Test262.SwitchMatch.run_iff
#print axioms JsProof.Test262.SwitchMatch.Trace.frame
#print axioms JsProof.Test262.SwitchMatch.Program
#print axioms JsProof.Test262.SwitchMatch.Program.start
#print axioms JsProof.Test262.SwitchMatch.Observed
#print axioms JsProof.Test262.SwitchMatch.check
#print axioms JsProof.Test262.SwitchMatch.check_iff
#print axioms JsProof.Test262.SwitchMatch.lex
#print axioms JsProof.Test262.SwitchMatch.natural
#print axioms JsProof.Test262.SwitchMatch.entry
#print axioms JsProof.Test262.SwitchMatch.newNumber
#print axioms JsProof.Test262.SwitchMatch.key
#print axioms JsProof.Test262.SwitchMatch.op
#print axioms JsProof.Test262.SwitchMatch.update
#print axioms JsProof.Test262.SwitchMatch.casesOf
#print axioms JsProof.Test262.SwitchMatch.head
#print axioms JsProof.Test262.SwitchMatch.clause
#print axioms JsProof.Test262.SwitchMatch.failure
#print axioms JsProof.Test262.SwitchMatch.direct
#print axioms JsProof.Test262.SwitchMatch.saved
#print axioms JsProof.Test262.SwitchMatch.probes
#print axioms JsProof.Test262.SwitchMatch.parse
#print axioms JsProof.Test262.SwitchMatch.Pass
#print axioms JsProof.Test262.SwitchMatch.pass_both
#print axioms JsProof.Test262.SwitchMatch.replay
