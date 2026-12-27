import Test262StringOwnMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringOwnMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_number : checked r#"var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}
try{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

theorem value_skip : checked r#"var item={valueOf(){throw 'ignored';},toString(){throw 'oops';},charCodeAt:String.prototype.charCodeAt}
try{var result=item.charCodeAt(-3);throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

theorem value_fallback : checked r#"var item={valueOf(){throw 'oops';},toString(){return {};},substring:String.prototype.substring}
try{var result=item.substring(1,2);throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

theorem value_symbol : checked r#"var item={toString(){throw 'ignored';},[Symbol.toPrimitive](){throw 'oops';},indexOf:String.prototype.indexOf}
try{var result=item.indexOf('x');throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

theorem value_null : checked r#"var item={toString:null,valueOf(){throw 'oops';},codePointAt:String.prototype.codePointAt}
try{var result=item.codePointAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

theorem value_missing : checked r#"var item={valueOf(){throw 'oops';},toString(){return {};},lastIndexOf:String.prototype.lastIndexOf}
try{var result=item.lastIndexOf('q');throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some true := by kernel_rfl

end JsProof.Test262.StringOwnMethod.Controls

#print axioms JsProof.Test262.StringOwnMethod.Controls.value_number
#print axioms JsProof.Test262.StringOwnMethod.Controls.value_skip
#print axioms JsProof.Test262.StringOwnMethod.Controls.value_fallback
#print axioms JsProof.Test262.StringOwnMethod.Controls.value_symbol
#print axioms JsProof.Test262.StringOwnMethod.Controls.value_null
#print axioms JsProof.Test262.StringOwnMethod.Controls.value_missing
