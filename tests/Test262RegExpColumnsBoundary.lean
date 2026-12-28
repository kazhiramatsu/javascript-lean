import Test262RegExpColumns
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpColumns.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_opposite : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<inputs.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_unknown : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(missing[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<RegExp.length;j++){var out=(new RegExp(RegExp[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_stale : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==terms[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_crossed : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(terms[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var terms=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(terms[j]);if((out===null)||(out[0]!==terms[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_stray : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");void 0;" = false := by kernel_rfl

theorem excluded_counter : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j??terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_newline : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j\n++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_new_name : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");terms=[\"\\\\x41\",\"\\\\x2e\"];newXs=[\"A\",\".\"];var ok=true;for(j=0;j<terms.length;j++){out=(new RegExp(terms[j])).exec(newXs[j]);if((out===null)||(out[0]!==newXs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_new_target : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\",\".\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");terms=[\"\\\\x41\",\"\\\\x2e\"];inputs=[\"A\",\".\"];var ok=true;for(j=0;j<terms.length;j++){other=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_right_length : accepted "var terms=[\"\\\\x41\",\"\\\\x2e\"];var inputs=[\"A\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_multi : accepted "var terms=[\"\\\\u1234\"];var inputs=[\"xy\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_non_hex : accepted "var terms=[\"\\\\x4g\"];var inputs=[\"A\"];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

theorem excluded_empty : accepted "var terms=[];var inputs=[];var ok=true;for(var j=0;j<terms.length;j++){var out=(new RegExp(terms[j])).exec(inputs[j]);if((out===null)||(out[0]!==inputs[j])){ok=false;}}assert.sameValue(ok,true,\"all\");" = false := by kernel_rfl

end JsProof.Test262.RegExpColumns.Boundary

#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_opposite
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_stale
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_crossed
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_stray
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_counter
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_new_name
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_new_target
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_right_length
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_multi
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_non_hex
#print axioms JsProof.Test262.RegExpColumns.Boundary.excluded_empty
