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

theorem errors_wrong : checked r#"var item={valueOf(){throw 'oops';},toString(){return {};},slice:String.prototype.slice}
try{var result=item.slice();throw new Test262Error('did not throw');}catch(e){if(e!=='different'){throw new Test262Error('problem '+e);}}"# = some false := by kernel_rfl

theorem errors_normal : checked r#"var item={valueOf(){throw 'oops';},toString(){return 'word';},charAt:String.prototype.charAt}
try{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some false := by kernel_rfl

theorem errors_symbol : checked r#"var item={toString(){throw 'oops';},[Symbol.toPrimitive](){throw 'bad';},charAt:String.prototype.charAt}
try{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some false := by kernel_rfl

theorem errors_noncallable : checked r#"var item={toString:1,valueOf:42,charAt:String.prototype.charAt}
try{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}"# = some false := by kernel_rfl

end JsProof.Test262.StringOwnMethod.Controls

#print axioms JsProof.Test262.StringOwnMethod.Controls.errors_wrong
#print axioms JsProof.Test262.StringOwnMethod.Controls.errors_normal
#print axioms JsProof.Test262.StringOwnMethod.Controls.errors_symbol
#print axioms JsProof.Test262.StringOwnMethod.Controls.errors_noncallable
