import Test262ReturnFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ReturnFlow.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def sample (gap wanted : String) :=
  "assert.sameValue(function(){return" ++ gap ++ "4;}()," ++ wanted ++ ",'probe');"

theorem separator :
    accepted (sample (String.ofList [Char.ofNat 8233]) "undefined") = true := by kernel_rfl
theorem no_gap : accepted (sample " " "undefined") = false := by kernel_rfl
theorem line_feed : accepted (sample "\n" "undefined") = true := by kernel_rfl
theorem carriage_return : accepted (sample "\r" "undefined") = true := by kernel_rfl
theorem line_separator :
    accepted (sample (String.ofList [Char.ofNat 8232]) "undefined") = true := by kernel_rfl
theorem comment : accepted (sample "/*\n*/" "undefined") = true := by kernel_rfl
theorem same_line : accepted (sample " " "4") = true := by kernel_rfl

def short (want : String) :=
  "var __evaluated;__evaluated=(function(){return;})();" ++
  "if(__evaluated!==" ++ want ++ "){throw new Test262Error('value');}"

theorem omitted : accepted (short "undefined") = true := by kernel_rfl
theorem not_null : accepted (short "null") = false := by kernel_rfl

def triangular (stop want : String) :=
  "var sum=0;(function innerTest(){for(var i=1;i<=8;i++){" ++
  "if(i===" ++ stop ++ "){return\n;}sum+=i;}})();" ++
  "assert.sameValue(sum," ++ want ++ ",'early');"

theorem returned : accepted (triangular "4" "6") = true := by kernel_rfl
theorem off_by_one : accepted (triangular "4" "10") = false := by kernel_rfl
theorem unreachable : accepted (triangular "9" "36") = false := by kernel_rfl

def actions (gap : String) :=
  "var x1=2;function myfunc1(){x1++;return;x1*=3;}" ++
  "myfunc1();if(x1!==3)throw new Test262Error('a'+x1);" ++
  "var x2=4;function myfunc2(){x2++;return" ++ gap ++ "x2;x2*=3;}" ++
  "myfunc2();if(x2!==5)throw new Test262Error('b'+x2);" ++
  "var x3=1;function myfunc3(){x3++;return;return x3;x3*=5;}" ++
  "if(myfunc3()!==undefined)throw new Test262Error('c'+myfunc3());"

theorem state : accepted (actions " ") = true := by kernel_rfl
theorem split : accepted (actions "\n") = false := by kernel_rfl
theorem trailing : accepted (actions " " ++ "f();") = false := by kernel_rfl

end JsProof.Test262.ReturnFlow.Tests

#print axioms JsProof.Test262.ReturnFlow.invoke
#print axioms JsProof.Test262.ReturnFlow.Invocation
#print axioms JsProof.Test262.ReturnFlow.invoke_iff
#print axioms JsProof.Test262.ReturnFlow.unique
#print axioms JsProof.Test262.ReturnFlow.leave
#print axioms JsProof.Test262.ReturnFlow.returns
#print axioms JsProof.Test262.ReturnFlow.preempts
#print axioms JsProof.Test262.ReturnFlow.without_expression
#print axioms JsProof.Test262.ReturnFlow.preserves_previous
#print axioms JsProof.Test262.ReturnFlow.Form
#print axioms JsProof.Test262.ReturnFlow.Form.result
#print axioms JsProof.Test262.ReturnFlow.update
#print axioms JsProof.Test262.ReturnFlow.read
#print axioms JsProof.Test262.ReturnFlow.times
#print axioms JsProof.Test262.ReturnFlow.exit
#print axioms JsProof.Test262.ReturnFlow.counter
#print axioms JsProof.Test262.ReturnFlow.exact_update
#print axioms JsProof.Test262.ReturnFlow.leave_now
#print axioms JsProof.Test262.ReturnFlow.counter_return
#print axioms JsProof.Test262.ReturnFlow.counter_called
#print axioms JsProof.Test262.ReturnFlow.Spec
#print axioms JsProof.Test262.ReturnFlow.Counters
#print axioms JsProof.Test262.ReturnFlow.Spec.safe
#print axioms JsProof.Test262.ReturnFlow.checkCounters
#print axioms JsProof.Test262.ReturnFlow.CountersDone
#print axioms JsProof.Test262.ReturnFlow.checkCounters_iff
#print axioms JsProof.Test262.ReturnFlow.branch
#print axioms JsProof.Test262.ReturnFlow.add
#print axioms JsProof.Test262.ReturnFlow.sumBody
#print axioms JsProof.Test262.ReturnFlow.machine
#print axioms JsProof.Test262.ReturnFlow.transfer
#print axioms JsProof.Test262.ReturnFlow.transfer_body
#print axioms JsProof.Test262.ReturnFlow.prior
#print axioms JsProof.Test262.ReturnFlow.Total
#print axioms JsProof.Test262.ReturnFlow.Total.task
#print axioms JsProof.Test262.ReturnFlow.Total.endOf
#print axioms JsProof.Test262.ReturnFlow.Total.action
#print axioms JsProof.Test262.ReturnFlow.total_trace
#print axioms JsProof.Test262.ReturnFlow.total_exact
#print axioms JsProof.Test262.ReturnFlow.checkTotal
#print axioms JsProof.Test262.ReturnFlow.TotalDone
#print axioms JsProof.Test262.ReturnFlow.checkTotal_iff
#print axioms JsProof.Test262.ReturnFlow.guardCheck
#print axioms JsProof.Test262.ReturnFlow.guard_pass
#print axioms JsProof.Test262.ReturnFlow.guard_fail
#print axioms JsProof.Test262.ReturnFlow.guard_iff
#print axioms JsProof.Test262.ReturnFlow.counter_checks
#print axioms JsProof.Test262.ReturnFlow.bare
#print axioms JsProof.Test262.ReturnFlow.assigned
#print axioms JsProof.Test262.ReturnFlow.bare_returns
#print axioms JsProof.Test262.ReturnFlow.compare
#print axioms JsProof.Test262.ReturnFlow.BareDone
#print axioms JsProof.Test262.ReturnFlow.compare_iff
#print axioms JsProof.Test262.ReturnFlow.Line
#print axioms JsProof.Test262.ReturnFlow.Line.body
#print axioms JsProof.Test262.ReturnFlow.Line.result
#print axioms JsProof.Test262.ReturnFlow.actual
#print axioms JsProof.Test262.ReturnFlow.checkLine
#print axioms JsProof.Test262.ReturnFlow.ObservedLines
#print axioms JsProof.Test262.ReturnFlow.checkLines
#print axioms JsProof.Test262.ReturnFlow.checkLines_iff
#print axioms JsProof.Test262.ReturnFlow.Program
#print axioms JsProof.Test262.ReturnFlow.check
#print axioms JsProof.Test262.ReturnFlow.Observed
#print axioms JsProof.Test262.ReturnFlow.check_iff
#print axioms JsProof.Test262.ReturnFlow.timesAssign
#print axioms JsProof.Test262.ReturnFlow.piece
#print axioms JsProof.Test262.ReturnFlow.scan
#print axioms JsProof.Test262.ReturnFlow.lex
#print axioms JsProof.Test262.ReturnFlow.line_breaks
#print axioms JsProof.Test262.ReturnFlow.line
#print axioms JsProof.Test262.ReturnFlow.more
#print axioms JsProof.Test262.ReturnFlow.simple
#print axioms JsProof.Test262.ReturnFlow.current
#print axioms JsProof.Test262.ReturnFlow.declaration
#print axioms JsProof.Test262.ReturnFlow.counterCase
#print axioms JsProof.Test262.ReturnFlow.triple
#print axioms JsProof.Test262.ReturnFlow.total
#print axioms JsProof.Test262.ReturnFlow.parse
#print axioms JsProof.Test262.ReturnFlow.Pass
#print axioms JsProof.Test262.ReturnFlow.pass_both
#print axioms JsProof.Test262.ReturnFlow.replay
#print axioms JsProof.Test262.ReturnFlow.Tests.separator
#print axioms JsProof.Test262.ReturnFlow.Tests.no_gap
#print axioms JsProof.Test262.ReturnFlow.Tests.line_feed
#print axioms JsProof.Test262.ReturnFlow.Tests.carriage_return
#print axioms JsProof.Test262.ReturnFlow.Tests.line_separator
#print axioms JsProof.Test262.ReturnFlow.Tests.comment
#print axioms JsProof.Test262.ReturnFlow.Tests.same_line
#print axioms JsProof.Test262.ReturnFlow.Tests.omitted
#print axioms JsProof.Test262.ReturnFlow.Tests.not_null
#print axioms JsProof.Test262.ReturnFlow.Tests.returned
#print axioms JsProof.Test262.ReturnFlow.Tests.off_by_one
#print axioms JsProof.Test262.ReturnFlow.Tests.unreachable
#print axioms JsProof.Test262.ReturnFlow.Tests.state
#print axioms JsProof.Test262.ReturnFlow.Tests.split
#print axioms JsProof.Test262.ReturnFlow.Tests.trailing
