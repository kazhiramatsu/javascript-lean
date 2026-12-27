import Test262StringSplit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSplit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem regular_limit : checked r#"var x="6a27z"; var r=/\d+/; var y=x.split(r,2); var given=["","a"]; assert.sameValue(y.constructor,Array); assert.sameValue(y.length,given.length); for(var p=0; p<given.length; p++){ assert.sameValue(y[p],given[p]); }"# = some true := by kernel_rfl

theorem regular_range : checked r#"var x=new String("e2v"); var r=new RegExp("[a-z]"); var y=x.split(r); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],""); assert.sameValue(y[1],"2"); assert.sameValue(y[2],"");"# = some true := by kernel_rfl

theorem regular_space : checked r#"var y="x \ty".split(/\s+/); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"x"); assert.sameValue(y[1],"y");"# = some true := by kernel_rfl

theorem regular_digit : checked r#"var y="A1B233".split(new RegExp("\\d+")); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],"A"); assert.sameValue(y[1],"B"); assert.sameValue(y[2],"");"# = some true := by kernel_rfl

theorem regular_empty : checked r#"var x="cd"; var y=x.split(new RegExp); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; i++){ assert.sameValue(x.charAt(i), y[i]); }"# = some true := by kernel_rfl

theorem regular_empty_source : checked r#"var y="".split(new RegExp()); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,0); "# = some true := by kernel_rfl

theorem regular_nonempty : checked r#"var y="".split(/a/); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some true := by kernel_rfl

theorem regular_greedy : checked r#"var y="A112B".split(/\d+/); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,4); assert.sameValue(y[0],"A"); assert.sameValue(y[1],""); assert.sameValue(y[2],""); assert.sameValue(y[3],"B");"# = some false := by kernel_rfl

theorem regular_end : checked r#"var y="a9".split(/9/); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"a");"# = some false := by kernel_rfl

theorem regular_wronglimit : checked r#"var y="xy".split(new RegExp,1); var given=["x","y"]; assert.sameValue(y.constructor,Array); assert.sameValue(y.length,given.length); for(var p=0; p<given.length; p++){ assert.sameValue(y[p],given[p]); }"# = some false := by kernel_rfl

end JsProof.Test262.StringSplit.Controls

#print axioms JsProof.Test262.StringSplit.Controls.regular_limit
#print axioms JsProof.Test262.StringSplit.Controls.regular_range
#print axioms JsProof.Test262.StringSplit.Controls.regular_space
#print axioms JsProof.Test262.StringSplit.Controls.regular_digit
#print axioms JsProof.Test262.StringSplit.Controls.regular_empty
#print axioms JsProof.Test262.StringSplit.Controls.regular_empty_source
#print axioms JsProof.Test262.StringSplit.Controls.regular_nonempty
#print axioms JsProof.Test262.StringSplit.Controls.regular_greedy
#print axioms JsProof.Test262.StringSplit.Controls.regular_end
#print axioms JsProof.Test262.StringSplit.Controls.regular_wronglimit
