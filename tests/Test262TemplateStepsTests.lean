import Test262TemplateSteps
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateSteps.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false



def orderCase (first second : String) :=
  "var tag=function(templateObject,a,b,c){callCount++;assert.sameValue(a,0);" ++
  "assert.sameValue(b,1);assert.sameValue(c,2);};var i=0;var callCount;" ++
  "assert.sameValue(`" ++ first ++ "`,'x01');i=0;callCount=0;tag`" ++
  second ++ "`;assert.sameValue(callCount,1);"

def three := "${i++}${i++}${i++}"
theorem post_order : accepts (orderCase "x${i++}${i++}" three) = true := by kernel_rfl

theorem array_readback :
    accepts "var b=[`${1}2`/2,`8`/4];assert.sameValue(b[0]+b[1],8,'sum');" =
      true := by kernel_rfl

theorem newline :
    accepts "var a=`12`\n/2/3;assert.sameValue(a,2,'left fold');" =
      true := by kernel_rfl

theorem not_numeric :
    accepts "var b=`n`/5;assert.sameValue(b,NaN,'NaN');" =
      true := by kernel_rfl

theorem postfix_comment : accepts (orderCase "x${i/*\n*/++}${i++}" three) =
    false := by kernel_rfl
theorem argument_count : accepts (orderCase "x${i++}${i++}" "${i++}${i++}") =
    false := by kernel_rfl
theorem wrong_text : accepts (orderCase "x${i++}" three) = false := by kernel_rfl
theorem wrong_association :
    accepts "var a=`12`/2/3;assert.sameValue(a,18,'wrong');" =
      false := by kernel_rfl
theorem wrong_index :
    accepts "var b=[`1`/1,`2`/1];assert.sameValue(b[0]+b[0],2,'alias');" =
      false := by kernel_rfl
theorem regexp_excluded :
    accepts "var e=`${/a/.source}`;assert.sameValue(e,'a','sensitive');" =
      false := by kernel_rfl


end JsProof.Test262.TemplateSteps.Tests

#print axioms JsProof.Test262.TemplateSteps.numeric
#print axioms JsProof.Test262.TemplateSteps.globalId
#print axioms JsProof.Test262.TemplateSteps.beginScript
#print axioms JsProof.Test262.TemplateSteps.read
#print axioms JsProof.Test262.TemplateSteps.write
#print axioms JsProof.Test262.TemplateSteps.readback
#print axioms JsProof.Test262.TemplateSteps.post
#print axioms JsProof.Test262.TemplateSteps.Incremented
#print axioms JsProof.Test262.TemplateSteps.post_iff
#print axioms JsProof.Test262.TemplateSteps.Incremented.retains
#print axioms JsProof.Test262.TemplateSteps.collect
#print axioms JsProof.Test262.TemplateSteps.Collected
#print axioms JsProof.Test262.TemplateSteps.collect_iff
#print axioms JsProof.Test262.TemplateSteps.Collected.size
#print axioms JsProof.Test262.TemplateSteps.Collected.deterministic
#print axioms JsProof.Test262.TemplateSteps.PrimitiveResults
#print axioms JsProof.Test262.TemplateSteps.hole_transfer
#print axioms JsProof.Test262.TemplateSteps.spans_transfer
#print axioms JsProof.Test262.TemplateSteps.order_preserved
#print axioms JsProof.Test262.TemplateSteps.increment_primitive
#print axioms JsProof.Test262.TemplateSteps.Order.Case
#print axioms JsProof.Test262.TemplateSteps.Order.prepared
#print axioms JsProof.Test262.TemplateSteps.Order.initial
#print axioms JsProof.Test262.TemplateSteps.Order.reset
#print axioms JsProof.Test262.TemplateSteps.Order.fresh
#print axioms JsProof.Test262.TemplateSteps.Order.empty_map
#print axioms JsProof.Test262.TemplateSteps.Order.execute
#print axioms JsProof.Test262.TemplateSteps.Order.Steps
#print axioms JsProof.Test262.TemplateSteps.Order.Observed
#print axioms JsProof.Test262.TemplateSteps.Order.execute_iff
#print axioms JsProof.Test262.TemplateSteps.Order.Steps.both
#print axioms JsProof.Test262.TemplateSteps.Division.operand
#print axioms JsProof.Test262.TemplateSteps.Division.LiteralValue
#print axioms JsProof.Test262.TemplateSteps.Division.operand_iff
#print axioms JsProof.Test262.TemplateSteps.Division.simple
#print axioms JsProof.Test262.TemplateSteps.Division.transfers
#print axioms JsProof.Test262.TemplateSteps.Division.independent
#print axioms JsProof.Test262.TemplateSteps.Division.Term
#print axioms JsProof.Test262.TemplateSteps.Division.term
#print axioms JsProof.Test262.TemplateSteps.Division.Divided
#print axioms JsProof.Test262.TemplateSteps.Division.term_iff
#print axioms JsProof.Test262.TemplateSteps.Division.Probe
#print axioms JsProof.Test262.TemplateSteps.Division.install
#print axioms JsProof.Test262.TemplateSteps.Division.project
#print axioms JsProof.Test262.TemplateSteps.Division.step
#print axioms JsProof.Test262.TemplateSteps.Division.ReadAt
#print axioms JsProof.Test262.TemplateSteps.Division.element_iff
#print axioms JsProof.Test262.TemplateSteps.Division.Compared
#print axioms JsProof.Test262.TemplateSteps.Division.step_iff
#print axioms JsProof.Test262.TemplateSteps.Division.run
#print axioms JsProof.Test262.TemplateSteps.Division.ComparedAll
#print axioms JsProof.Test262.TemplateSteps.Division.run_iff
#print axioms JsProof.Test262.TemplateSteps.Division.initial
#print axioms JsProof.Test262.TemplateSteps.Division.check
#print axioms JsProof.Test262.TemplateSteps.Division.Effects
#print axioms JsProof.Test262.TemplateSteps.Division.check_iff
#print axioms JsProof.Test262.TemplateSteps.Program
#print axioms JsProof.Test262.TemplateSteps.lex
#print axioms JsProof.Test262.TemplateSteps.Read.natural
#print axioms JsProof.Test262.TemplateSteps.Read.more
#print axioms JsProof.Test262.TemplateSteps.Read.divided
#print axioms JsProof.Test262.TemplateSteps.Read.term
#print axioms JsProof.Test262.TemplateSteps.Read.expected
#print axioms JsProof.Test262.TemplateSteps.Read.variableName
#print axioms JsProof.Test262.TemplateSteps.Read.probe
#print axioms JsProof.Test262.TemplateSteps.Read.update
#print axioms JsProof.Test262.TemplateSteps.Read.compare
#print axioms JsProof.Test262.TemplateSteps.Read.order
#print axioms JsProof.Test262.TemplateSteps.Read.script
#print axioms JsProof.Test262.TemplateSteps.parse
#print axioms JsProof.Test262.TemplateSteps.parse_iff
#print axioms JsProof.Test262.TemplateSteps.check
#print axioms JsProof.Test262.TemplateSteps.Effects
#print axioms JsProof.Test262.TemplateSteps.check_iff
#print axioms JsProof.Test262.TemplateSteps.Pass
#print axioms JsProof.Test262.TemplateSteps.pass_both
#print axioms JsProof.Test262.TemplateSteps.replay
#print axioms JsProof.Test262.TemplateSteps.Pass.source
#print axioms JsProof.Test262.TemplateSteps.Tests.post_order
#print axioms JsProof.Test262.TemplateSteps.Tests.array_readback
#print axioms JsProof.Test262.TemplateSteps.Tests.newline
#print axioms JsProof.Test262.TemplateSteps.Tests.not_numeric
#print axioms JsProof.Test262.TemplateSteps.Tests.postfix_comment
#print axioms JsProof.Test262.TemplateSteps.Tests.argument_count
#print axioms JsProof.Test262.TemplateSteps.Tests.wrong_text
#print axioms JsProof.Test262.TemplateSteps.Tests.wrong_association
#print axioms JsProof.Test262.TemplateSteps.Tests.wrong_index
#print axioms JsProof.Test262.TemplateSteps.Tests.regexp_excluded
