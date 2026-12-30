import Test262StringSplitEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitEval.Boundary

private def admitted (s : String) : Bool :=
  match parse (Assignments.ascii s) with
  | none => false
  | some c => match c.selector with
    | .regexp p => valid p
    | _ => true

theorem excluded_eval_call : admitted r#"eval(foo)"# = false := by kernel_rfl
theorem excluded_access : admitted r#"'pxr'[method](/x/)"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"'pxr'.split(/x/g)"# = false := by kernel_rfl
theorem excluded_comma : admitted r#"'pxr'.split(/x/), 0"# = false := by kernel_rfl
theorem excluded_mutable : admitted r#"String.prototype.split = sideEffect"# = false := by kernel_rfl
theorem excluded_limit : admitted r#"'pxr'.split(/x/, f())"# = false := by kernel_rfl
theorem excluded_subject : admitted r#"str.split(/x/)"# = false := by kernel_rfl
theorem excluded_separator : admitted r#"'pxr'.split(x)"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"'pxr'.split(/x/, ()=>1)"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"'pxr'.split(/x/);"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"'pxr'.split(/x)"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"'pxr'.split(/\t/)"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_eval_call
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_access
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_flag
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_comma
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_mutable
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_limit
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_subject
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_separator
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_callback
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_dangling
#print axioms JsProof.Test262.StringSplitEval.Boundary.excluded_escaped

end JsProof.Test262.StringSplitEval.Boundary
