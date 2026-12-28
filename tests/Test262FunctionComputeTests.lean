import Test262FunctionCompute
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionCompute.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def four (callee expected : String) :=
  "var __func=function __exp__func(arg){if(arg===1){return arg;}else{return " ++
  callee ++ "(arg-1)*arg;}};var fact_of_3=__func(4);" ++
  "if(fact_of_3!==" ++ expected ++ "){throw new Test262Error('bad'+fact_of_3);}"

theorem twenty_four : accepted (four "__exp__func" "24") = true := by kernel_rfl
theorem wrong : accepted (four "__exp__func" "23") = false := by kernel_rfl

theorem captured_only : accepted (four "__func" "24") = false := by kernel_rfl
theorem leftover : accepted (four "__exp__func" "24" ++ "x();") = false := by kernel_rfl
theorem too_wide : Read.input .inline 23 0 [] = none := by kernel_rfl
theorem no_predecessor : Read.input .declaration 0 1 [] = none := by kernel_rfl

theorem exact_third : check (.factorial .declaration 2 6) = true := by kernel_rfl
theorem too_little :
    Recursive.call (Recursive.allocated false .inline) 3 (.ofNat 3) = none := by
  exact Recursive.too_small (Recursive.computes false .inline (d := 3) Recursive.zero_to_three)
    (show 3 < 4 by decide)

theorem callback : check (.callback 4 2 10) = true := by kernel_rfl
theorem wrong_order : check (.callback 4 2 9) = false := by kernel_rfl
theorem nested : check (.nested 4 2 9 15 (GeneratorMeta.ascii "function")) = true := by kernel_rfl
theorem mismatch : check (.nested 4 2 9 15 (GeneratorMeta.ascii "object")) = false := by kernel_rfl

theorem coerce :
    check (.coerce 1 [49] [49,49] (GeneratorMeta.ascii "undefined")) = true := by kernel_rfl

theorem return_line : accepted
    ("var x=(function __func(arg){return\narg})(3);" ++
     "if(x!==3){throw new Test262Error(''+x);}" ++
     "if(typeof __func!=='undefined'){throw new Test262Error(''+typeof __func);}") =
    false := by kernel_rfl

theorem negative_zero : NumberOps.Exact (.number .negZero) 0 :=
  same_number (x := .posZero) (y := .negZero) (z := 0)
    (by kernel_rfl) (by unfold NumberOps.Exact; kernel_rfl)


end JsProof.Test262.FunctionCompute.Tests

#print axioms JsProof.Test262.FunctionCompute.Recursive.Form
#print axioms JsProof.Test262.FunctionCompute.Recursive.Form.target
#print axioms JsProof.Test262.FunctionCompute.Recursive.Form.stopping
#print axioms JsProof.Test262.FunctionCompute.Recursive.point
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure.captured
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure.activation
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure.recurse
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure.test
#print axioms JsProof.Test262.FunctionCompute.Recursive.Closure.baseValue
#print axioms JsProof.Test262.FunctionCompute.Recursive.allocated
#print axioms JsProof.Test262.FunctionCompute.Recursive.local_first
#print axioms JsProof.Test262.FunctionCompute.Recursive.separate
#print axioms JsProof.Test262.FunctionCompute.Recursive.self
#print axioms JsProof.Test262.FunctionCompute.Recursive.Answer
#print axioms JsProof.Test262.FunctionCompute.Recursive.smaller
#print axioms JsProof.Test262.FunctionCompute.Recursive.finish
#print axioms JsProof.Test262.FunctionCompute.Recursive.call
#print axioms JsProof.Test262.FunctionCompute.Recursive.Returns
#print axioms JsProof.Test262.FunctionCompute.Recursive.positive
#print axioms JsProof.Test262.FunctionCompute.Recursive.sound
#print axioms JsProof.Test262.FunctionCompute.Recursive.enabled
#print axioms JsProof.Test262.FunctionCompute.Recursive.complete
#print axioms JsProof.Test262.FunctionCompute.Recursive.call_iff
#print axioms JsProof.Test262.FunctionCompute.Recursive.unique
#print axioms JsProof.Test262.FunctionCompute.Recursive.too_small
#print axioms JsProof.Test262.FunctionCompute.Recursive.factorial
#print axioms JsProof.Test262.FunctionCompute.Recursive.represents
#print axioms JsProof.Test262.FunctionCompute.Recursive.represented
#print axioms JsProof.Test262.FunctionCompute.Recursive.exactAt
#print axioms JsProof.Test262.FunctionCompute.Recursive.below
#print axioms JsProof.Test262.FunctionCompute.Recursive.target
#print axioms JsProof.Test262.FunctionCompute.Recursive.expected
#print axioms JsProof.Test262.FunctionCompute.Recursive.exact_values
#print axioms JsProof.Test262.FunctionCompute.Recursive.computes
#print axioms JsProof.Test262.FunctionCompute.Recursive.exact_budget
#print axioms JsProof.Test262.FunctionCompute.Recursive.zero_to_three
#print axioms JsProof.Test262.FunctionCompute.Recursive.one_to_three
#print axioms JsProof.Test262.FunctionCompute.Recursive.three
#print axioms JsProof.Test262.FunctionCompute.Recursive.Form.name
#print axioms JsProof.Test262.FunctionCompute.Recursive.Definition
#print axioms JsProof.Test262.FunctionCompute.Recursive.prepare
#print axioms JsProof.Test262.FunctionCompute.Recursive.installed
#print axioms JsProof.Test262.FunctionCompute.Recursive.report
#print axioms JsProof.Test262.FunctionCompute.Recursive.readings
#print axioms JsProof.Test262.FunctionCompute.Recursive.observable
#print axioms JsProof.Test262.FunctionCompute.Recursive.eval
#print axioms JsProof.Test262.FunctionCompute.Recursive.outcome
#print axioms JsProof.Test262.FunctionCompute.Recursive.result
#print axioms JsProof.Test262.FunctionCompute.Recursive.trace
#print axioms JsProof.Test262.FunctionCompute.Inline.Shape
#print axioms JsProof.Test262.FunctionCompute.Inline.Shape.params
#print axioms JsProof.Test262.FunctionCompute.Inline.Shape.actual
#print axioms JsProof.Test262.FunctionCompute.Inline.activate
#print axioms JsProof.Test262.FunctionCompute.Inline.invoke
#print axioms JsProof.Test262.FunctionCompute.Inline.value
#print axioms JsProof.Test262.FunctionCompute.Inline.argument
#print axioms JsProof.Test262.FunctionCompute.Inline.numeral
#print axioms JsProof.Test262.FunctionCompute.Inline.publish
#print axioms JsProof.Test262.FunctionCompute.Inline.local_name
#print axioms JsProof.Test262.FunctionCompute.Inline.run
#print axioms JsProof.Test262.FunctionCompute.Inline.reports
#print axioms JsProof.Test262.FunctionCompute.Fields.Input
#print axioms JsProof.Test262.FunctionCompute.Fields.obj
#print axioms JsProof.Test262.FunctionCompute.Fields.read
#print axioms JsProof.Test262.FunctionCompute.Fields.run
#print axioms JsProof.Test262.FunctionCompute.Fields.result
#print axioms JsProof.Test262.FunctionCompute.Fields.own
#print axioms JsProof.Test262.FunctionCompute.Fields.same
#print axioms JsProof.Test262.FunctionCompute.Parameters.prefixCall
#print axioms JsProof.Test262.FunctionCompute.Parameters.readBack
#print axioms JsProof.Test262.FunctionCompute.Parameters.increment
#print axioms JsProof.Test262.FunctionCompute.Parameters.nested
#print axioms JsProof.Test262.FunctionCompute.Parameters.plus
#print axioms JsProof.Test262.FunctionCompute.Parameters.nested_value
#print axioms JsProof.Test262.FunctionCompute.Parameters.both_written
#print axioms JsProof.Test262.FunctionCompute.Parameters.dispatch
#print axioms JsProof.Test262.FunctionCompute.Parameters.multiply
#print axioms JsProof.Test262.FunctionCompute.Parameters.value
#print axioms JsProof.Test262.FunctionCompute.Parameters.selected
#print axioms JsProof.Test262.FunctionCompute.Parameters.declined
#print axioms JsProof.Test262.FunctionCompute.Program
#print axioms JsProof.Test262.FunctionCompute.tag
#print axioms JsProof.Test262.FunctionCompute.measured
#print axioms JsProof.Test262.FunctionCompute.invokeBoth
#print axioms JsProof.Test262.FunctionCompute.single
#print axioms JsProof.Test262.FunctionCompute.execute
#print axioms JsProof.Test262.FunctionCompute.Program.actual
#print axioms JsProof.Test262.FunctionCompute.Program.required
#print axioms JsProof.Test262.FunctionCompute.runs
#print axioms JsProof.Test262.FunctionCompute.Agrees
#print axioms JsProof.Test262.FunctionCompute.compareValues
#print axioms JsProof.Test262.FunctionCompute.compare_iff
#print axioms JsProof.Test262.FunctionCompute.check
#print axioms JsProof.Test262.FunctionCompute.Observed
#print axioms JsProof.Test262.FunctionCompute.check_iff
#print axioms JsProof.Test262.FunctionCompute.lex
#print axioms JsProof.Test262.FunctionCompute.Read.kind
#print axioms JsProof.Test262.FunctionCompute.Read.ret
#print axioms JsProof.Test262.FunctionCompute.Read.call
#print axioms JsProof.Test262.FunctionCompute.Read.arg
#print axioms JsProof.Test262.FunctionCompute.Read.factExpression
#print axioms JsProof.Test262.FunctionCompute.Read.input
#print axioms JsProof.Test262.FunctionCompute.Read.input_iff
#print axioms JsProof.Test262.FunctionCompute.Read.recovers
#print axioms JsProof.Test262.FunctionCompute.Read.recursive
#print axioms JsProof.Test262.FunctionCompute.Read.inlineRec
#print axioms JsProof.Test262.FunctionCompute.Read.identity
#print axioms JsProof.Test262.FunctionCompute.Read.join
#print axioms JsProof.Test262.FunctionCompute.Read.begin
#print axioms JsProof.Test262.FunctionCompute.Read.close
#print axioms JsProof.Test262.FunctionCompute.Read.literal
#print axioms JsProof.Test262.FunctionCompute.Read.prefixInc
#print axioms JsProof.Test262.FunctionCompute.Read.nested
#print axioms JsProof.Test262.FunctionCompute.Read.callback
#print axioms JsProof.Test262.FunctionCompute.Read.field
#print axioms JsProof.Test262.FunctionCompute.Read.pair
#print axioms JsProof.Test262.FunctionCompute.grammar
#print axioms JsProof.Test262.FunctionCompute.parse
#print axioms JsProof.Test262.FunctionCompute.parse_iff
#print axioms JsProof.Test262.FunctionCompute.Pass
#print axioms JsProof.Test262.FunctionCompute.pass_both
#print axioms JsProof.Test262.FunctionCompute.replay
#print axioms JsProof.Test262.FunctionCompute.Pass.result
#print axioms JsProof.Test262.FunctionCompute.Observed.recursive
#print axioms JsProof.Test262.FunctionCompute.Agrees.head
#print axioms JsProof.Test262.FunctionCompute.comparison
#print axioms JsProof.Test262.FunctionCompute.same_number
#print axioms JsProof.Test262.FunctionCompute.Observed.expected_integer
#print axioms JsProof.Test262.FunctionCompute.Tests.twenty_four
#print axioms JsProof.Test262.FunctionCompute.Tests.wrong
#print axioms JsProof.Test262.FunctionCompute.Tests.captured_only
#print axioms JsProof.Test262.FunctionCompute.Tests.leftover
#print axioms JsProof.Test262.FunctionCompute.Tests.too_wide
#print axioms JsProof.Test262.FunctionCompute.Tests.no_predecessor
#print axioms JsProof.Test262.FunctionCompute.Tests.exact_third
#print axioms JsProof.Test262.FunctionCompute.Tests.too_little
#print axioms JsProof.Test262.FunctionCompute.Tests.callback
#print axioms JsProof.Test262.FunctionCompute.Tests.wrong_order
#print axioms JsProof.Test262.FunctionCompute.Tests.nested
#print axioms JsProof.Test262.FunctionCompute.Tests.mismatch
#print axioms JsProof.Test262.FunctionCompute.Tests.coerce
#print axioms JsProof.Test262.FunctionCompute.Tests.return_line
#print axioms JsProof.Test262.FunctionCompute.Tests.negative_zero
