import Test262StringConcat
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringConcat.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_order : checked r#"if('a'.concat('b','c')!=='acb'){throw new Test262Error('difference'+'a'.concat('b','c'));}"# = some false := by kernel_rfl

theorem errors_type : checked r#"if('2'.concat(1)!==21){throw new Test262Error('difference'+'2'.concat(1));}"# = some false := by kernel_rfl

theorem errors_second : checked r#"var input={toString:function(){return 'x';},valueOf(){return 7;}}
var first='a';
if(first.concat(input)!=='ax'){throw new Test262Error('difference'+first.concat(input));}
if(first.concat(input)!=='a7'){throw new Test262Error('difference'+first.concat(input));}"# = some false := by kernel_rfl

theorem errors_late : checked r#"var receiver=new Number();receiver.concat=String.prototype.concat;
if(receiver.concat(late)!=='0null'){throw new Test262Error('difference'+receiver.concat(late));}
var late;"# = some false := by kernel_rfl

end JsProof.Test262.StringConcat.Controls

#print axioms JsProof.Test262.StringConcat.Controls.errors_order
#print axioms JsProof.Test262.StringConcat.Controls.errors_type
#print axioms JsProof.Test262.StringConcat.Controls.errors_second
#print axioms JsProof.Test262.StringConcat.Controls.errors_late
