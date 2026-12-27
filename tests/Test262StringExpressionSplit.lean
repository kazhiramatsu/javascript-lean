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

theorem split_left : checked r#"const x="🎈";assert.sameValue(x.slice(0,1).isWellFormed(),false);"# = some true := by kernel_rfl

theorem split_right : checked r#"var y="🚲";assert.sameValue(y.slice(1).toWellFormed(),"\uFFFD");"# = some true := by kernel_rfl

theorem split_chain : checked r#"var y="a🚲z";assert.sameValue(y.slice(-3).substring(2,0).toWellFormed(),"\uD83D\uDEB2");"# = some true := by kernel_rfl

theorem split_join : checked r#"var a="\ud83d";var b="\ude80";assert.sameValue((a+b).toWellFormed(),"🚀");"# = some true := by kernel_rfl

theorem split_reverse : checked r#"var a="\ud83d";var b="\ude80";assert.sameValue((b+a).toWellFormed(),"\ufffd"+"\ufffd");"# = some true := by kernel_rfl

theorem split_hazard : checked r#"var a="\ud83d";var b="\ude80";assert.sameValue((b+a).isWellFormed(),true);"# = some false := by kernel_rfl

theorem split_wrong : checked r#"let a="𝄞";assert.sameValue(a.slice(0,1).toWellFormed(),a);"# = some false := by kernel_rfl

theorem split_interior : checked r#"var rocket="🚀";var first=rocket.slice(0,1);assert.sameValue((first+'q').isWellFormed(),true);"# = some false := by kernel_rfl

end JsProof.Test262.StringExpression.Controls

#print axioms JsProof.Test262.StringExpression.Controls.split_left
#print axioms JsProof.Test262.StringExpression.Controls.split_right
#print axioms JsProof.Test262.StringExpression.Controls.split_chain
#print axioms JsProof.Test262.StringExpression.Controls.split_join
#print axioms JsProof.Test262.StringExpression.Controls.split_reverse
#print axioms JsProof.Test262.StringExpression.Controls.split_hazard
#print axioms JsProof.Test262.StringExpression.Controls.split_wrong
#print axioms JsProof.Test262.StringExpression.Controls.split_interior
