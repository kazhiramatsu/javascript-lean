import Test262StringCaseChecks
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseChecks.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem caught_text : checked r#"var recv={toString:function(){throw 'bad';}}
recv.toUpperCase=String.prototype.toUpperCase;
try{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='bad'){throw new Test262Error('unexpected failure');}
}"# = some true := by kernel_rfl

theorem caught_priority : checked r#"var recv={valueOf:function(){throw 'late';},toString:function(){throw 'early';}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='early'){throw new Test262Error('unexpected failure');}
}"# = some true := by kernel_rfl

theorem caught_exotic : checked r#"var recv={[Symbol.toPrimitive]:function(){throw 'raw';},toString:function(){return 'x';}}
recv.toUpperCase=String.prototype.toUpperCase;
try{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='raw'){throw new Test262Error('unexpected failure');}
}"# = some true := by kernel_rfl

theorem caught_wrong : checked r#"var recv={toString:function(){throw 'x';}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='y'){throw new Test262Error('unexpected failure');}
}"# = some false := by kernel_rfl

theorem caught_normal : checked r#"var recv={toString:function(){return 'x';}}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='x'){throw new Test262Error('unexpected failure');}
}"# = some false := by kernel_rfl

theorem caught_null : checked r#"var recv={toString:null,valueOf:null}
recv.toLowerCase=String.prototype.toLowerCase;
try{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {
if(err!=='bad'){throw new Test262Error('unexpected failure');}
}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseChecks.Controls

#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_text
#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_priority
#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_exotic
#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_wrong
#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_normal
#print axioms JsProof.Test262.StringCaseChecks.Controls.caught_null
