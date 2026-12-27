import Test262SymbolConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_both : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';return {};}};seen='';assert.throws(TypeError,function(){Symbol(input);});assert.sameValue(seen,'tv');"# = some true := by kernel_rfl

theorem errors_neither : checked r#"var seen,input;input={toString:null,valueOf:null};seen='';assert.throws(TypeError,function(){Symbol(input);});assert.sameValue(seen,'');"# = some true := by kernel_rfl

theorem errors_immediate : checked r#"var seen,input;input={toString:function(){seen+='t';throw new Test262Error();},valueOf:function(){seen+='v';return {};}};seen='';assert.throws(Test262Error,function(){Symbol(input);});assert.sameValue(seen,'t');"# = some true := by kernel_rfl

theorem errors_fallback : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';throw new Test262Error();}};seen='';assert.throws(Test262Error,function(){Symbol(input);});assert.sameValue(seen,'tv');"# = some true := by kernel_rfl

theorem errors_wrong : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';throw new Test262Error();}};seen='';assert.throws(TypeError,function(){Symbol(input);});assert.sameValue(seen,'tv');"# = some false := by kernel_rfl

theorem errors_unexpected : checked r#"var seen,input;input={toString:function(){seen+='t';return null;},valueOf:function(){seen+='v';return {};}};seen='';assert.throws(TypeError,function(){Symbol(input);});assert.sameValue(seen,'t');"# = some false := by kernel_rfl

end JsProof.Test262.SymbolConversion.Controls

#print axioms JsProof.Test262.SymbolConversion.Controls.errors_both
#print axioms JsProof.Test262.SymbolConversion.Controls.errors_neither
#print axioms JsProof.Test262.SymbolConversion.Controls.errors_immediate
#print axioms JsProof.Test262.SymbolConversion.Controls.errors_fallback
#print axioms JsProof.Test262.SymbolConversion.Controls.errors_wrong
#print axioms JsProof.Test262.SymbolConversion.Controls.errors_unexpected
