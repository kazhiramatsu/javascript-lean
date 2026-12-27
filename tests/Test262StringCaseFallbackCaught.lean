import Test262StringCaseFallback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseFallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem caught_lower : checked r#"var recv={valueOf:function(){throw 'Upper';},toString:function(){return {};}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='Upper'){throw new Test262Error('unexpected failure');}
}"# = some true := by kernel_rfl

theorem caught_upper : checked r#"var recv={valueOf:function(){throw 'raw';},toString:function(){return {};}}
recv.toUpperCase=String.prototype.toUpperCase;
try{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='raw'){throw new Test262Error('unexpected failure');}
}"# = some true := by kernel_rfl

theorem caught_case : checked r#"var recv={valueOf:function(){throw 'Ab';},toString:function(){return {};}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='ab'){throw new Test262Error('unexpected failure');}
}"# = some false := by kernel_rfl

theorem caught_other : checked r#"var recv={valueOf:function(){throw 'thrown';},toString:function(){return {};}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='expected'){throw new Test262Error('unexpected failure');}
}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseFallback.Controls

#print axioms JsProof.Test262.StringCaseFallback.Controls.caught_lower
#print axioms JsProof.Test262.StringCaseFallback.Controls.caught_upper
#print axioms JsProof.Test262.StringCaseFallback.Controls.caught_case
#print axioms JsProof.Test262.StringCaseFallback.Controls.caught_other
