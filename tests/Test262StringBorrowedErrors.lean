import Test262StringBorrowed
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringBorrowed.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_first : checked r#"var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==55)||(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}"# = some false := by kernel_rfl

theorem errors_second : checked r#"var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==51)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}"# = some false := by kernel_rfl

theorem errors_order : checked r#"var q={toString:function(){return '\u0061';}}
var n={valueOf:function(){return {};},toString:function(){return '2';}}
if('banana'.indexOf(q,n)!==1){throw new Test262Error('order '+('banana'.indexOf(q,n)));}"# = some false := by kernel_rfl

theorem errors_nan : checked r#"var q={toString(){return 'a';}};var n={valueOf(){return {};},toString(){}};if('banana'.lastIndexOf(q,n)!==1){throw new Test262Error('position');}"# = some false := by kernel_rfl

theorem errors_skip : checked r#"var q={toString(){throw 'called';}};if(('ad'.indexOf('d')!==0)||('ad'.indexOf(q)!==1)){throw new Test262Error('no');}"# = some false := by kernel_rfl

end JsProof.Test262.StringBorrowed.Controls

#print axioms JsProof.Test262.StringBorrowed.Controls.errors_first
#print axioms JsProof.Test262.StringBorrowed.Controls.errors_second
#print axioms JsProof.Test262.StringBorrowed.Controls.errors_order
#print axioms JsProof.Test262.StringBorrowed.Controls.errors_nan
#print axioms JsProof.Test262.StringBorrowed.Controls.errors_skip
