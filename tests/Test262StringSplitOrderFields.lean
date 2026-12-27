import Test262StringSplitOrder
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSplitOrder.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fields_single : checked r#"var splitKey={toString(){return "|";}}
var count={valueOf(){return true;}}
var y="red|blue".split(splitKey,count); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"red");"# = some true := by kernel_rfl

theorem fields_fallback : checked r#"var delim={toString:function(){return ":";}}; var n={valueOf:function(){return {};},toString:function(){return "2";}}; var y="ab::cd".split(delim,n); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"ab"); assert.sameValue(y[1],"");"# = some true := by kernel_rfl

theorem fields_receiver : checked r#"const n={valueOf(){return -1;}}; var num=new Number(433); num.split=String.prototype.split; var y=num.split(3,n); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],"4"); assert.sameValue(y[1],""); assert.sameValue(y[2],"");"# = some true := by kernel_rfl

theorem fields_default : checked r#"let sep={valueOf(){throw "never";},toString(){return "a";}}; var y="aa".split(sep); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],""); assert.sameValue(y[1],""); assert.sameValue(y[2],"");"# = some true := by kernel_rfl

theorem fields_exotic : checked r#"let sep={[Symbol.toPrimitive](){return 24;}}; var y="424".split(sep); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"4"); assert.sameValue(y[1],"");"# = some true := by kernel_rfl

theorem fields_bad_count : checked r#"let n={valueOf(){return 0;}}; var y="a".split("",n); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"a");"# = some false := by kernel_rfl

theorem fields_bad_sep : checked r#"let sep={toString(){return "b";},valueOf(){return "c";}}; var y="abc".split(sep); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"ab"); assert.sameValue(y[1],"");"# = some false := by kernel_rfl

end JsProof.Test262.StringSplitOrder.Controls

#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_single
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_fallback
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_receiver
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_default
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_exotic
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_bad_count
#print axioms JsProof.Test262.StringSplitOrder.Controls.fields_bad_sep
