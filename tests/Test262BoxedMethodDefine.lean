import Test262BoxedMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoxedMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem define_date : checked r#"var d=new Date(0);Object.defineProperty(d,'toString',{value:Boolean.prototype.toString});assert.throws(TypeError,()=>{d.toString();});"# = some true := by kernel_rfl

theorem define_right : checked r#"var d=new Number(1);Object.defineProperty(d,'valueOf',{value:Number.prototype.valueOf});assert.throws(TypeError,()=>{d.valueOf();});"# = some false := by kernel_rfl

theorem define_catch : checked r#"try{var t=new Boolean();t.valueOf=Number.prototype.valueOf;var v=t.valueOf();throw new Test262Error();}catch(err){assert(err instanceof TypeError);}"# = some true := by kernel_rfl

theorem define_control : checked r#"try{var t=new Number(1);t.valueOf=Number.prototype.valueOf;var v=t.valueOf();throw new Test262Error();}catch(err){assert(err instanceof TypeError);}"# = some false := by kernel_rfl

end JsProof.Test262.BoxedMethod.Controls

#print axioms JsProof.Test262.BoxedMethod.Controls.define_date
#print axioms JsProof.Test262.BoxedMethod.Controls.define_right
#print axioms JsProof.Test262.BoxedMethod.Controls.define_catch
#print axioms JsProof.Test262.BoxedMethod.Controls.define_control
