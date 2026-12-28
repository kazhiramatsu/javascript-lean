import Test262RegExpColumns
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpColumns.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wide_lower : checked r#"var terms=["\\u04a7","\\u2200"];var inputs=["ҧ","∀"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some true := by kernel_rfl

theorem wide_bom : checked r#"var terms=["\\uFEff","\\u00A0"];var inputs=["﻿"," "];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some true := by kernel_rfl

theorem wide_lone : checked r#"var terms=["\\ud843","\\uDc00"];var inputs=["\ud843","\udc00"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpColumns.Controls

#print axioms JsProof.Test262.RegExpColumns.Controls.wide_lower
#print axioms JsProof.Test262.RegExpColumns.Controls.wide_bom
#print axioms JsProof.Test262.RegExpColumns.Controls.wide_lone
