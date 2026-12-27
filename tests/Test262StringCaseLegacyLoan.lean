import Test262StringCaseLegacy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseLegacy.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem loan_object : checked r#"var box=new Object(true);box.toUpperCase=String.prototype.toUpperCase;if(box.toUpperCase() !== 'TRUE'){throw new Test262Error('flag '+(box.toUpperCase()));}"# = some true := by kernel_rfl

theorem loan_ordinary : checked r#"var cell={toString:function(){return 'aB';}}
cell.toLowerCase=String.prototype.toLowerCase;
if(cell.toLowerCase() !== 'ab'){throw new Test262Error('value '+cell.toLowerCase());}"# = some true := by kernel_rfl

theorem loan_primitive : checked r#"Number.prototype.toUpperCase=String.prototype.toUpperCase;if((Number.NEGATIVE_INFINITY).toUpperCase() !== '-INFINITY'){throw new Test262Error('primitive');}"# = some true := by kernel_rfl

theorem loan_nan : checked r#"Number.prototype.toLowerCase=String.prototype.toLowerCase;if(NaN.toLowerCase() !== 'nan'){throw new Test262Error('NaN');}"# = some true := by kernel_rfl

theorem loan_array : checked r#"var x=new Array('x','ß');x.toUpperCase=String.prototype.toUpperCase;if(x.toUpperCase() !== 'X,SS'){throw new Test262Error('array');}"# = some true := by kernel_rfl

theorem loan_alias : checked r#"var x=new Boolean(false);var y=x;y.toUpperCase=String.prototype.toUpperCase;if(x.toUpperCase() !== 'FALSE'){throw new Test262Error('alias');}"# = some true := by kernel_rfl

theorem loan_wrong : checked r#"var box=new Object(false);box.toUpperCase=String.prototype.toUpperCase;if(box.toUpperCase() !== 'TRUE'){throw new Test262Error('flag '+(box.toUpperCase()));}"# = some false := by kernel_rfl

theorem loan_throw : checked r#"var x={toString:function(){throw new Test262Error('error');}};x.toLowerCase=String.prototype.toLowerCase;if(x.toLowerCase() !== 'ok'){throw new Test262Error('throw');}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseLegacy.Controls

#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_object
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_ordinary
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_primitive
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_nan
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_array
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_alias
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_wrong
#print axioms JsProof.Test262.StringCaseLegacy.Controls.loan_throw
