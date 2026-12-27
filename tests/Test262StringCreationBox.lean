import Test262StringCreation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCreation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem box_kind : checked r#"var b=new String; if(typeof b!=='object'){throw new Test262Error('type '+typeof b);} if(b.constructor!==String){throw new Test262Error('wrong '+b.constructor);} if(b===''){throw new Test262Error('strict');} if(b!=''){throw new Test262Error('value '+b);}"# = some true := by kernel_rfl

theorem box_parent : checked r#"var item=new String(false); if(!(String.prototype.isPrototypeOf(item))){throw new Test262Error('link');} if(item!=false+''){throw new Test262Error('base');}"# = some true := by kernel_rfl

theorem box_primitive : checked r#"var item=String(1); if(typeof item!=='object'){throw new Test262Error('expected box');}"# = some false := by kernel_rfl

theorem box_identical : checked r#"var obj=new String('A'); if(obj!=='A'){throw new Test262Error('strict');}"# = some false := by kernel_rfl

theorem box_contents : checked r#"var obj=new String(undefined); if(obj!=''){throw new Test262Error('unexpected argument');}"# = some false := by kernel_rfl

theorem box_twice : checked r#"var word=new String(.009); if(word!='0.009'){throw new Test262Error('first');} word=new String(1.0); if(word!=1.0+''){throw new Test262Error('second');}"# = some true := by kernel_rfl

theorem box_division : checked r#"var old=new String(NaN); if(old!=(8/'nope')+''){throw new Test262Error('not a number');}"# = some true := by kernel_rfl

end JsProof.Test262.StringCreation.Controls

#print axioms JsProof.Test262.StringCreation.Controls.box_kind
#print axioms JsProof.Test262.StringCreation.Controls.box_parent
#print axioms JsProof.Test262.StringCreation.Controls.box_primitive
#print axioms JsProof.Test262.StringCreation.Controls.box_identical
#print axioms JsProof.Test262.StringCreation.Controls.box_contents
#print axioms JsProof.Test262.StringCreation.Controls.box_twice
#print axioms JsProof.Test262.StringCreation.Controls.box_division
