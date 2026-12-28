import Test262RegExpStatementEval
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStatementEval.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_callee : accepted "var out = other('{}/x/;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_indirect : accepted "var out = (0,eval)('{}/x/;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_prefix : accepted "var out = eval('var x=1; {}/x/;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_trailing : accepted "var out = eval('{name:8}/x/g;throw 1;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_outer : accepted "var out = eval('{}/a/;');\nvar sample = 37; thrown();" = false := by kernel_rfl

theorem excluded_alias : accepted "var out = eval('{}/a/;');\nvar out = 37;" = false := by kernel_rfl

theorem excluded_ctor : accepted "var out = eval('class C {}/C/;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_digits : accepted "var out = eval('{}/x/g;');\nvar sample = 9007199254740993;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var eval = eval('{}/x/;');\nvar sample = 37;" = false := by kernel_rfl

theorem excluded_object : accepted "var out = eval('({name:0})/1/g;');\nvar sample = 37;" = false := by kernel_rfl

end JsProof.Test262.RegExpStatementEval.Boundary

#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_callee
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_prefix
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_outer
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_ctor
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_digits
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpStatementEval.Boundary.excluded_object
