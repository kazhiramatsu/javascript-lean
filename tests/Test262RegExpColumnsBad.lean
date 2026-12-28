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

theorem bad_last : checked r#"var terms=["\\x41","\\x2e"];var inputs=["A","."];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");terms=["\\u0043"];inputs=["c"];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some false := by kernel_rfl

theorem bad_first : checked r#"var terms=["\\u0043"];var inputs=["c"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");terms=["\\x41","\\x2e"];inputs=["A","."];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some false := by kernel_rfl

theorem bad_alias : checked r#"var terms=["\\x25","\\x26"];var inputs=["%","%"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some false := by kernel_rfl

theorem bad_fold : checked r#"var terms=["\\x61"];var inputs=["A"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,"all");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpColumns.Controls

#print axioms JsProof.Test262.RegExpColumns.Controls.bad_last
#print axioms JsProof.Test262.RegExpColumns.Controls.bad_first
#print axioms JsProof.Test262.RegExpColumns.Controls.bad_alias
#print axioms JsProof.Test262.RegExpColumns.Controls.bad_fold
