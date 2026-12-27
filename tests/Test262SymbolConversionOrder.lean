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

theorem order_first : checked r#"var seen,input;input={toString:function(){seen+='t';},valueOf:function(){seen+='v';return {};}};seen='';assert.sameValue(Symbol(input).description,'undefined');assert.sameValue(seen,'t');"# = some true := by kernel_rfl

theorem order_second : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';return 42;}};seen='a';assert.sameValue(Symbol(input).description,'42');assert.sameValue(seen,'atv');"# = some true := by kernel_rfl

theorem order_skip : checked r#"var seen,input;input={toString:null,valueOf:function(){seen+='v';return 'ok';}};seen='';Symbol(input);assert.sameValue(seen,'v');"# = some true := by kernel_rfl

theorem order_missing : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'t');"# = some false := by kernel_rfl

theorem order_wrong : checked r#"var seen,input;input={toString:function(){seen+='t';return {};},valueOf:function(){seen+='v';}};seen='';Symbol(input);assert.sameValue(seen,'vt');"# = some false := by kernel_rfl

theorem order_absence : checked r#"var seen,input;input={toString:function(){seen+='t';},valueOf:null};seen='';assert.sameValue(Symbol(input).description,undefined);assert.sameValue(seen,'t');"# = some false := by kernel_rfl

end JsProof.Test262.SymbolConversion.Controls

#print axioms JsProof.Test262.SymbolConversion.Controls.order_first
#print axioms JsProof.Test262.SymbolConversion.Controls.order_second
#print axioms JsProof.Test262.SymbolConversion.Controls.order_skip
#print axioms JsProof.Test262.SymbolConversion.Controls.order_missing
#print axioms JsProof.Test262.SymbolConversion.Controls.order_wrong
#print axioms JsProof.Test262.SymbolConversion.Controls.order_absence
