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

theorem reset_next : checked r#"var terms=["\\x41","\\x2e"];var inputs=["A","."];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");terms=["\\u04a7","\\u2200"];inputs=["ҧ","∀"];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some true := by kernel_rfl

theorem reset_many : checked r#"var terms=["\\u04a7","\\u2200"];var inputs=["ҧ","∀"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");terms=["\\x41","\\x2e"];inputs=["A","."];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");terms=["\\u04a7","\\u2200"];inputs=["ҧ","∀"];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpColumns.Controls

#print axioms JsProof.Test262.RegExpColumns.Controls.reset_next
#print axioms JsProof.Test262.RegExpColumns.Controls.reset_many
