import Test262StringExpression
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringExpression.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem edges_alias : checked r#"let f=String.prototype.trimStart;var a='\u2006';var b='🙂';assert.sameValue(f.call(a+b+a),b+a);"# = some true := by kernel_rfl

theorem edges_right : checked r#"const f=String.prototype.trimEnd;var a='\x0c';assert.sameValue(f.call(a+'Q'+a),a+'Q');"# = some true := by kernel_rfl

theorem edges_both : checked r#"const s="  ";assert.sameValue((s+"名"+s).trim(),"名");"# = some true := by kernel_rfl

theorem edges_asi : checked r#"var s="東";
assert.sameValue(s.trim(),s)
assert.sameValue((s+"京").isWellFormed(),true);"# = some true := by kernel_rfl

theorem edges_literal : checked r#"assert.sameValue(("A"+"\u2029"+"B").trim(),"A"+"\u2029"+"B");"# = some true := by kernel_rfl

theorem edges_loss : checked r#"var s='\x0c';assert.sameValue((s+"abc"+s).trimStart(),"abc");"# = some false := by kernel_rfl

theorem edges_reorder : checked r#"var a="🙂";var b="!";assert.sameValue((a+b).trimEnd(),b+a);"# = some false := by kernel_rfl

end JsProof.Test262.StringExpression.Controls

#print axioms JsProof.Test262.StringExpression.Controls.edges_alias
#print axioms JsProof.Test262.StringExpression.Controls.edges_right
#print axioms JsProof.Test262.StringExpression.Controls.edges_both
#print axioms JsProof.Test262.StringExpression.Controls.edges_asi
#print axioms JsProof.Test262.StringExpression.Controls.edges_literal
#print axioms JsProof.Test262.StringExpression.Controls.edges_loss
#print axioms JsProof.Test262.StringExpression.Controls.edges_reorder
