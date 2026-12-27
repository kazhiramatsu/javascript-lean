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

theorem transfer_array : checked r#"var x=new Array(3,1,4); x.split=String.prototype.split; var y=x.split(","); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,3); assert.sameValue(y[0],"3"); assert.sameValue(y[1],"1"); assert.sameValue(y[2],"4");"# = some true := by kernel_rfl

theorem transfer_bool : checked r#"var x=new Object(false); x.split=String.prototype.split; var y=x.split(false); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],""); assert.sameValue(y[1],"");"# = some true := by kernel_rfl

theorem transfer_num : checked r#"var x=new Number(9007199254740993); Number.prototype.split=String.prototype.split; var y=x.split(7); var given=["900","199254","40992"]; assert.sameValue(y.constructor,Array); assert.sameValue(y.length,given.length); for(var p=0; p<given.length; p++){ assert.sameValue(y[p],given[p]); }"# = some true := by kernel_rfl

theorem transfer_round : checked r#"var x=new Number(9007199254740993); Number.prototype.split=String.prototype.split; var y=x.split(); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"9007199254740993");"# = some false := by kernel_rfl

theorem transfer_text : checked r#"var x=new String; x.split=String.prototype.split; var y=x.split(""); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some false := by kernel_rfl

theorem transfer_borrow : checked r#"var x={}; x.split=String.prototype.split; var y=x.split(); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"[object Object]");"# = some true := by kernel_rfl

end JsProof.Test262.StringSplit.Controls

#print axioms JsProof.Test262.StringSplit.Controls.transfer_array
#print axioms JsProof.Test262.StringSplit.Controls.transfer_bool
#print axioms JsProof.Test262.StringSplit.Controls.transfer_num
#print axioms JsProof.Test262.StringSplit.Controls.transfer_round
#print axioms JsProof.Test262.StringSplit.Controls.transfer_text
#print axioms JsProof.Test262.StringSplit.Controls.transfer_borrow
