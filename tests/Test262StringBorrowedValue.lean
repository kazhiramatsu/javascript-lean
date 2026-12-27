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

theorem value_boxed : checked r#"var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}"# = some true := by kernel_rfl

theorem value_order : checked r#"var q={toString:function(){return '\u0061';}}
var n={valueOf:function(){return {};},toString:function(){return '2';}}
if('banana'.indexOf(q,n)!==3){throw new Test262Error('order '+('banana'.indexOf(q,n)));}"# = some true := by kernel_rfl

theorem value_default : checked r#"var q={toString(){return 'a';}};var n={valueOf(){return {};},toString(){}};if('banana'.lastIndexOf(q,n)!==5){throw new Test262Error('position');}"# = some true := by kernel_rfl

theorem value_false : checked r#"if(('seed'.charAt(false)!=='s')||('seed'.charAt(true)!=='e')){throw new Test262Error('no');}"# = some true := by kernel_rfl

theorem value_same : checked r#"var n={valueOf(){return 1;}};if(('rain'.substring(n)!=='ain')||('rain'.substring(n,2)!=='a')){throw new Test262Error('no');}"# = some true := by kernel_rfl

theorem value_symbol : checked r#"var q={[Symbol.toPrimitive](){return 'b';},toString(){throw 'wrong';}};if('abc'.indexOf(q)!==1){throw new Test262Error('bad');}"# = some true := by kernel_rfl

theorem value_surrogate : checked r#"if(('\ud800'.charCodeAt()!==55296)||('\udfff'.charCodeAt()!==57343)){throw new Test262Error('no');}"# = some true := by kernel_rfl

end JsProof.Test262.StringBorrowed.Controls

#print axioms JsProof.Test262.StringBorrowed.Controls.value_boxed
#print axioms JsProof.Test262.StringBorrowed.Controls.value_order
#print axioms JsProof.Test262.StringBorrowed.Controls.value_default
#print axioms JsProof.Test262.StringBorrowed.Controls.value_false
#print axioms JsProof.Test262.StringBorrowed.Controls.value_same
#print axioms JsProof.Test262.StringBorrowed.Controls.value_symbol
#print axioms JsProof.Test262.StringBorrowed.Controls.value_surrogate
