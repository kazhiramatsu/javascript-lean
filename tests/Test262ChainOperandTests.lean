import Test262ChainOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainOperand.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def exampleCall (gap value dots : String) :=
  "function fn(arg1,arg2,arg3=8){return" ++ gap ++ "arg1+arg2+arg3;}" ++
  "assert.sameValue(fn?.(1,2),11,'a');assert.sameValue(String?.(9),'9','b');" ++
  "assert.sameValue(fn?.(" ++ dots ++ "[4,6,8])," ++ value ++ ",'c');"

def ternary (start rhs : String) :=
  "const value=" ++ start ++ ":false;assert.sameValue(" ++ rhs ++ ",value);"

example : accepts (exampleCall " " "18" "...") = true := by kernel_rfl
example : accepts (ternary "true?.125" ".1250") = true := by kernel_rfl

example : accepts (exampleCall "/*\n*/" "18" "...") = false := by kernel_rfl
example : accepts (exampleCall " " "17" "...") = false := by kernel_rfl
example : accepts (exampleCall " " "18" "") = false := by kernel_rfl
example : accepts (exampleCall " " "18" "..") = false := by kernel_rfl
example : accepts (ternary "true?. 125" ".1250") = false := by kernel_rfl
example : accepts (ternary "false?.125" ".1250") = false := by kernel_rfl
example : accepts (ternary "true?.125" ".0125") = false := by kernel_rfl
example : accepts (ternary "true?.125x" ".125") = false := by kernel_rfl
example : accepts (ternary "true?.125" ".125" ++ "value;") = false := by kernel_rfl
example : accepts (ternary "true ? .125" ".125") = true := by kernel_rfl


end JsProof.Test262.ChainOperand.Tests

#print axioms JsProof.Test262.ChainOperand.Stream
#print axioms JsProof.Test262.ChainOperand.Scanner.part
#print axioms JsProof.Test262.ChainOperand.Scanner.scan
#print axioms JsProof.Test262.ChainOperand.Scanner.not_optional
#print axioms JsProof.Test262.ChainOperand.Scanner.consume
#print axioms JsProof.Test262.ChainOperand.Scanner.afterDecl
#print axioms JsProof.Test262.ChainOperand.lex
#print axioms JsProof.Test262.ChainOperand.Point.Fraction
#print axioms JsProof.Test262.ChainOperand.Point.Choice
#print axioms JsProof.Test262.ChainOperand.Point.conditional
#print axioms JsProof.Test262.ChainOperand.Point.parse
#print axioms JsProof.Test262.ChainOperand.Point.Fraction.value
#print axioms JsProof.Test262.ChainOperand.Point.Mathematically
#print axioms JsProof.Test262.ChainOperand.Point.value_iff
#print axioms JsProof.Test262.ChainOperand.Point.read
#print axioms JsProof.Test262.ChainOperand.Point.expression
#print axioms JsProof.Test262.ChainOperand.Point.branch
#print axioms JsProof.Test262.ChainOperand.Point.noHeap
#print axioms JsProof.Test262.ChainOperand.Point.check
#print axioms JsProof.Test262.ChainOperand.Point.Valid
#print axioms JsProof.Test262.ChainOperand.Point.check_iff
#print axioms JsProof.Test262.ChainOperand.Point.selected
#print axioms JsProof.Test262.ChainOperand.Spread.Log
#print axioms JsProof.Test262.ChainOperand.Spread.append
#print axioms JsProof.Test262.ChainOperand.Spread.inert
#print axioms JsProof.Test262.ChainOperand.Spread.selection
#print axioms JsProof.Test262.ChainOperand.Spread.step
#print axioms JsProof.Test262.ChainOperand.Spread.ordered
#print axioms JsProof.Test262.ChainOperand.Spread.layout
#print axioms JsProof.Test262.ChainOperand.Spread.arguments
#print axioms JsProof.Test262.ChainOperand.Spread.Delivered
#print axioms JsProof.Test262.ChainOperand.Spread.arguments_iff
#print axioms JsProof.Test262.ChainOperand.Call.start
#print axioms JsProof.Test262.ChainOperand.Call.user
#print axioms JsProof.Test262.ChainOperand.Call.builtin
#print axioms JsProof.Test262.ChainOperand.Call.length
#print axioms JsProof.Test262.ChainOperand.Call.sum
#print axioms JsProof.Test262.ChainOperand.Call.body
#print axioms JsProof.Test262.ChainOperand.Call.missing
#print axioms JsProof.Test262.ChainOperand.Call.supplied
#print axioms JsProof.Test262.ChainOperand.Call.stringify
#print axioms JsProof.Test262.ChainOperand.Call.converted
#print axioms JsProof.Test262.ChainOperand.Call.Arguments
#print axioms JsProof.Test262.ChainOperand.Call.args
#print axioms JsProof.Test262.ChainOperand.Call.result
#print axioms JsProof.Test262.ChainOperand.Call.ops
#print axioms JsProof.Test262.ChainOperand.Call.evaluate
#print axioms JsProof.Test262.ChainOperand.Call.skipped
#print axioms JsProof.Test262.ChainOperand.Call.called
#print axioms JsProof.Test262.ChainOperand.Call.applied
#print axioms JsProof.Test262.ChainOperand.Call.materialized
#print axioms JsProof.Test262.ChainOperand.Call.spread_iff
#print axioms JsProof.Test262.ChainOperand.Call.Test
#print axioms JsProof.Test262.ChainOperand.Call.probe
#print axioms JsProof.Test262.ChainOperand.Call.probe_iff
#print axioms JsProof.Test262.ChainOperand.Call.test
#print axioms JsProof.Test262.ChainOperand.Call.History
#print axioms JsProof.Test262.ChainOperand.Call.test_iff
#print axioms JsProof.Test262.ChainOperand.Call.check
#print axioms JsProof.Test262.ChainOperand.Call.Valid
#print axioms JsProof.Test262.ChainOperand.Call.check_iff
#print axioms JsProof.Test262.ChainOperand.Read.callHead
#print axioms JsProof.Test262.ChainOperand.Read.message
#print axioms JsProof.Test262.ChainOperand.Read.script
#print axioms JsProof.Test262.ChainOperand.Program
#print axioms JsProof.Test262.ChainOperand.parse
#print axioms JsProof.Test262.ChainOperand.parse_call_iff
#print axioms JsProof.Test262.ChainOperand.parse_point_iff
#print axioms JsProof.Test262.ChainOperand.check
#print axioms JsProof.Test262.ChainOperand.Effects
#print axioms JsProof.Test262.ChainOperand.check_iff
#print axioms JsProof.Test262.ChainOperand.Pass
#print axioms JsProof.Test262.ChainOperand.pass_both
#print axioms JsProof.Test262.ChainOperand.replay
