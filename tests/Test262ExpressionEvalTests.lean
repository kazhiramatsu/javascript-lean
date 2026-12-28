import Test262ExpressionEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ExpressionEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def verify (term : String) :=
  "if(__evaluated!==" ++ term ++ "){throw new Test262Error('bad'+__evaluated);}"

def beginText := "var x,__evaluated;x='4+2|1===1';__evaluated=eval(x);" ++ verify "7"

def generatedText (last expected : String) := beginText ++
  "__evaluated=eval('3*'+x+'" ++ last ++ "');" ++ verify expected

theorem assembled : accepted (generatedText ">-1" "14") = true := by kernel_rfl

def numericSource (op : String) :=
  "var x,__evaluated;x=2;__evaluated=eval('x+3+x" ++ op ++ "7');" ++ verify "true" ++
  "__evaluated=eval('2+2+2==3');" ++ verify "false"

theorem caller_read : accepted (numericSource "==") = true := by kernel_rfl

theorem no_double_eval : accepted (numericSource "==eval('1')||") = false := by kernel_rfl

theorem wrong_implicit_cast :
    accepted (generatedText ">-1" "15") = false := by kernel_rfl

theorem unconsumed_operand :
    accepted (generatedText ">-1;1" "14") = false := by kernel_rfl

theorem operator_cut :
    accepted (generatedText ">" "14") = false := by kernel_rfl

theorem no_mutation :
    accepted (generatedText ";x=1" "14") = false := by kernel_rfl

theorem no_extra_eval :
    accepted (generatedText ">-1" "14" ++ "eval(x);") = false := by kernel_rfl

theorem malformed_exponent : decode (GeneratorMeta.ascii "1e+") = none :=
  by kernel_rfl

theorem product_before_sum :
    decode (GeneratorMeta.ascii "2+3*4") =
      some (.binary .add (.literal 2) (.binary .multiply (.literal 3) (.literal 4))) :=
  by kernel_rfl

theorem strict_before_or :
    decode (GeneratorMeta.ascii "9|1===1>-2") =
      some (.binary .bitOr (.literal 9) (.binary .strict (.literal 1)
        (.binary .greater (.literal 1) (.negate (.literal 2))))) :=
  by kernel_rfl

end JsProof.Test262.ExpressionEval.Tests

#print axioms JsProof.Test262.ExpressionEval.Prim
#print axioms JsProof.Test262.ExpressionEval.Prim.datum
#print axioms JsProof.Test262.ExpressionEval.Prim.numeric
#print axioms JsProof.Test262.ExpressionEval.Op
#print axioms JsProof.Test262.ExpressionEval.applyOp
#print axioms JsProof.Test262.ExpressionEval.strict_distinct
#print axioms JsProof.Test262.ExpressionEval.expanded_or
#print axioms JsProof.Test262.ExpressionEval.Expr
#print axioms JsProof.Test262.ExpressionEval.eval
#print axioms JsProof.Test262.ExpressionEval.Evaluates
#print axioms JsProof.Test262.ExpressionEval.eval_iff
#print axioms JsProof.Test262.ExpressionEval.Evaluates.unique
#print axioms JsProof.Test262.ExpressionEval.independent
#print axioms JsProof.Test262.ExpressionEval.piece
#print axioms JsProof.Test262.ExpressionEval.scan
#print axioms JsProof.Test262.ExpressionEval.Reader
#print axioms JsProof.Test262.ExpressionEval.atom
#print axioms JsProof.Test262.ExpressionEval.unary
#print axioms JsProof.Test262.ExpressionEval.Group
#print axioms JsProof.Test262.ExpressionEval.next
#print axioms JsProof.Test262.ExpressionEval.more
#print axioms JsProof.Test262.ExpressionEval.Fold
#print axioms JsProof.Test262.ExpressionEval.more_iff
#print axioms JsProof.Test262.ExpressionEval.group
#print axioms JsProof.Test262.ExpressionEval.grouped
#print axioms JsProof.Test262.ExpressionEval.product
#print axioms JsProof.Test262.ExpressionEval.addition
#print axioms JsProof.Test262.ExpressionEval.relational
#print axioms JsProof.Test262.ExpressionEval.equality
#print axioms JsProof.Test262.ExpressionEval.expression
#print axioms JsProof.Test262.ExpressionEval.Input
#print axioms JsProof.Test262.ExpressionEval.Input.numeric
#print axioms JsProof.Test262.ExpressionEval.Input.value
#print axioms JsProof.Test262.ExpressionEval.Argument
#print axioms JsProof.Test262.ExpressionEval.source
#print axioms JsProof.Test262.ExpressionEval.decode
#print axioms JsProof.Test262.ExpressionEval.Parsed
#print axioms JsProof.Test262.ExpressionEval.parsed_iff
#print axioms JsProof.Test262.ExpressionEval.direct
#print axioms JsProof.Test262.ExpressionEval.Executes
#print axioms JsProof.Test262.ExpressionEval.direct_iff
#print axioms JsProof.Test262.ExpressionEval.generated
#print axioms JsProof.Test262.ExpressionEval.Expected
#print axioms JsProof.Test262.ExpressionEval.Expected.result
#print axioms JsProof.Test262.ExpressionEval.Probe
#print axioms JsProof.Test262.ExpressionEval.Program
#print axioms JsProof.Test262.ExpressionEval.initial
#print axioms JsProof.Test262.ExpressionEval.state
#print axioms JsProof.Test262.ExpressionEval.begin
#print axioms JsProof.Test262.ExpressionEval.entered
#print axioms JsProof.Test262.ExpressionEval.after
#print axioms JsProof.Test262.ExpressionEval.step
#print axioms JsProof.Test262.ExpressionEval.Checked
#print axioms JsProof.Test262.ExpressionEval.step_iff
#print axioms JsProof.Test262.ExpressionEval.run
#print axioms JsProof.Test262.ExpressionEval.Observed
#print axioms JsProof.Test262.ExpressionEval.check
#print axioms JsProof.Test262.ExpressionEval.check_iff
#print axioms JsProof.Test262.ExpressionEval.post
#print axioms JsProof.Test262.ExpressionEval.lex
#print axioms JsProof.Test262.ExpressionEval.input
#print axioms JsProof.Test262.ExpressionEval.argument
#print axioms JsProof.Test262.ExpressionEval.expected
#print axioms JsProof.Test262.ExpressionEval.probe
#print axioms JsProof.Test262.ExpressionEval.initialTokens
#print axioms JsProof.Test262.ExpressionEval.parse
#print axioms JsProof.Test262.ExpressionEval.consumes
#print axioms JsProof.Test262.ExpressionEval.Pass
#print axioms JsProof.Test262.ExpressionEval.pass_both
#print axioms JsProof.Test262.ExpressionEval.replay
#print axioms JsProof.Test262.ExpressionEval.Tests.assembled
#print axioms JsProof.Test262.ExpressionEval.Tests.caller_read
#print axioms JsProof.Test262.ExpressionEval.Tests.no_double_eval
#print axioms JsProof.Test262.ExpressionEval.Tests.wrong_implicit_cast
#print axioms JsProof.Test262.ExpressionEval.Tests.unconsumed_operand
#print axioms JsProof.Test262.ExpressionEval.Tests.operator_cut
#print axioms JsProof.Test262.ExpressionEval.Tests.no_mutation
#print axioms JsProof.Test262.ExpressionEval.Tests.no_extra_eval
#print axioms JsProof.Test262.ExpressionEval.Tests.malformed_exponent
#print axioms JsProof.Test262.ExpressionEval.Tests.product_before_sum
#print axioms JsProof.Test262.ExpressionEval.Tests.strict_before_or
