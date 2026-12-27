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

theorem plain_short : checked r#"var x=new String("ie:e"); var y=x.split(":"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"ie"); assert.sameValue(y[1],"e");"# = some true := by kernel_rfl

theorem plain_absent : checked r#"var y="".split(); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some true := by kernel_rfl

theorem plain_only : checked r#"var y=String("xxx").split("xxx"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],""); assert.sameValue(y[1],"");"# = some true := by kernel_rfl

theorem plain_overlapping : checked r#"var y="kkkkk".split("kk"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],""); assert.sameValue(y[1],""); assert.sameValue(y[2],"k");"# = some true := by kernel_rfl

theorem plain_unicode : checked r#"var x = new String("\uD83D\uDE03z"); var y=x.split(""); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,x.length); for(var i=0; i<x.length; i++){ assert.sameValue(x.charAt(i), y[i]); }"# = some true := by kernel_rfl

theorem plain_limit : checked r#"var y="a.a.a".split(".",4294967297); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"a");"# = some true := by kernel_rfl

theorem plain_negative : checked r#"var y="----".split("-",-4294967294); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],""); assert.sameValue(y[1],"");"# = some true := by kernel_rfl

theorem plain_notnumber : checked r#"var y="xxx".split("x","no"); var given=[]; assert.sameValue(y.constructor,Array); assert.sameValue(y.length,given.length); assert.sameValue(y[0],given[0]);"# = some true := by kernel_rfl

theorem plain_null : checked r#"var y="null:null".split(null,void 0); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],""); assert.sameValue(y[1],":"); assert.sameValue(y[2],"");"# = some true := by kernel_rfl

theorem plain_omit : checked r#"var y="vundefinedz".split(undefined); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"vundefinedz");"# = some true := by kernel_rfl

theorem plain_wrong : checked r#"var y="b".split("b"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some false := by kernel_rfl

theorem plain_wrong_order : checked r#"var y="r a".split(" "); var given=["a","r"]; assert.sameValue(y.constructor,Array); assert.sameValue(y.length,given.length); for(var p=0; p<given.length; p++){ assert.sameValue(y[p],given[p]); }"# = some false := by kernel_rfl

theorem plain_wrong_float : checked r#"var y="aba".split("b",1.2); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"a"); assert.sameValue(y[1],"a");"# = some false := by kernel_rfl

end JsProof.Test262.StringSplit.Controls

#print axioms JsProof.Test262.StringSplit.Controls.plain_short
#print axioms JsProof.Test262.StringSplit.Controls.plain_absent
#print axioms JsProof.Test262.StringSplit.Controls.plain_only
#print axioms JsProof.Test262.StringSplit.Controls.plain_overlapping
#print axioms JsProof.Test262.StringSplit.Controls.plain_unicode
#print axioms JsProof.Test262.StringSplit.Controls.plain_limit
#print axioms JsProof.Test262.StringSplit.Controls.plain_negative
#print axioms JsProof.Test262.StringSplit.Controls.plain_notnumber
#print axioms JsProof.Test262.StringSplit.Controls.plain_null
#print axioms JsProof.Test262.StringSplit.Controls.plain_omit
#print axioms JsProof.Test262.StringSplit.Controls.plain_wrong
#print axioms JsProof.Test262.StringSplit.Controls.plain_wrong_order
#print axioms JsProof.Test262.StringSplit.Controls.plain_wrong_float
