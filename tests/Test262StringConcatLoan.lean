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

theorem loan_bool : checked r#"var receiver=new Boolean;receiver.concat=String.prototype.concat;
if(receiver.concat(true,1)!=='falsetrue1'){throw new Test262Error('difference'+receiver.concat(true,1));}"# = some true := by kernel_rfl

theorem loan_object : checked r#"var receiver=new Object(81);receiver.concat=String.prototype.concat;
if(receiver.concat(false,true)!=='81falsetrue'){throw new Test262Error('difference'+receiver.concat(false,true));}"# = some true := by kernel_rfl

theorem loan_zero : checked r#"var receiver=new Number();receiver.concat=String.prototype.concat;
if(receiver.concat(0,1,2,3,0xa,0xb,0xc,0xd)!=='0012310111213'){throw new Test262Error('difference');}"# = some true := by kernel_rfl

theorem loan_object_method : checked r#"var receiver={toString(){return 'text';}};receiver.concat=String.prototype.concat;
if(receiver.concat(7,x)!=='text7undefined'){throw new Test262Error('difference'+receiver.concat(7,x));}
var x;"# = some true := by kernel_rfl

theorem loan_fallback : checked r#"var item={toString(){return {};},valueOf(){return 'b';}};
if('a'.concat(item,item)!=='abb'){throw new Test262Error('difference'+'a'.concat(item,item));}"# = some true := by kernel_rfl

theorem loan_repeat : checked r#"var input={toString:function(){return 'x';},valueOf(){return 7;}}
var first='a';
if(first.concat(input)!=='ax'){throw new Test262Error('difference'+first.concat(input));}
if(first.concat(input,input,other)!=='axxundefined'){throw new Test262Error('difference'+first.concat(input,input,other));}
var other;"# = some true := by kernel_rfl

end JsProof.Test262.StringConcat.Controls

#print axioms JsProof.Test262.StringConcat.Controls.loan_bool
#print axioms JsProof.Test262.StringConcat.Controls.loan_object
#print axioms JsProof.Test262.StringConcat.Controls.loan_zero
#print axioms JsProof.Test262.StringConcat.Controls.loan_object_method
#print axioms JsProof.Test262.StringConcat.Controls.loan_fallback
#print axioms JsProof.Test262.StringConcat.Controls.loan_repeat
