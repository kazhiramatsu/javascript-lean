import Test262StringMutation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMutation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem edit_added : checked r#"var word=new String(3); if(word['__unit']!==undefined){throw new Test262Error('before '+word['__unit']);} String.prototype.__unit='meters'; if(word['__unit']!=='meters'){throw new Test262Error('after '+word['__unit']);}"# = some true := by kernel_rfl

theorem edit_shadow : checked r#"var word=new String('s'); word.__note='local'; String.prototype.__note='inherited'; if(word['__note']!=='local'){throw new Test262Error('shadow');}"# = some true := by kernel_rfl

theorem edit_method : checked r#"var item=new String('test'); item.toString=Object.prototype.toString; if(item.toString()!=='[object String]'){throw new Test262Error('tag');}"# = some true := by kernel_rfl

theorem edit_deleted : checked r#"delete String.prototype.toString; if(String.prototype.toString()!==''){throw new Test262Error('fallback');}"# = some false := by kernel_rfl

theorem edit_own : checked r#"var word=new String('q'); word.__key='a'; String.prototype.__key='b'; if(word['__key']!=='b'){throw new Test262Error('value');}"# = some false := by kernel_rfl

theorem edit_before : checked r#"var item=new String('u'); if(item.toString()!=='[object String]'){throw new Test262Error('tag');}"# = some false := by kernel_rfl

end JsProof.Test262.StringMutation.Controls

#print axioms JsProof.Test262.StringMutation.Controls.edit_added
#print axioms JsProof.Test262.StringMutation.Controls.edit_shadow
#print axioms JsProof.Test262.StringMutation.Controls.edit_method
#print axioms JsProof.Test262.StringMutation.Controls.edit_deleted
#print axioms JsProof.Test262.StringMutation.Controls.edit_own
#print axioms JsProof.Test262.StringMutation.Controls.edit_before
