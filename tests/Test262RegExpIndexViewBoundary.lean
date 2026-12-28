import Test262RegExpIndexView
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpIndexView.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_source : accepted "let text=\"qzq\";let hit=/q(p)?/d.exec(other);let spans=hit.indices;assert.sameValue(spans.length,hit.length);assert.sameValue(spans[1],undefined);" = false := by kernel_rfl

theorem excluded_shadow : accepted "let Array=/w(w)/d.exec(\"www\");let spans=Array.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "let text=\"qzq\";let hit=/q(p)?/d.exec(text);let text=hit.indices;assert.sameValue(text.length,hit.length);assert.sameValue(text[1],undefined);" = false := by kernel_rfl

theorem excluded_wrong_array : accepted "let text=\"qzq\";let hit=/q(p)?/d.exec(text);let spans=other.indices;assert.sameValue(spans.length,hit.length);assert.sameValue(spans[1],undefined);" = false := by kernel_rfl

theorem excluded_wrong_capture : accepted "let text=\"qzq\";let hit=/q(p)?/d.exec(text);let spans=hit.indices;assert.sameValue(spans.length,hit.length);assert.sameValue(spans[3],undefined);" = false := by kernel_rfl

theorem excluded_nested : accepted "let hit=/((w))/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_middle : accepted "let hit=/(w)w/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_raw_v : accepted "let hit=/w(w)/dv.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_duplicate_flag : accepted "let hit=/w(w)/dd.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_wrong_method : accepted "let hit=/w(w)/d.test(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_invalid : accepted "let hit=/w(/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_unknown : accepted "let hit=/w(w)/d.exec(\"www\");let spans=hit.indices;assert.sameValue(other[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_tail : accepted "let hit=/w(w)/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);step();" = false := by kernel_rfl

theorem excluded_prototype_escape : accepted "let hit=/w(w)/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans.__proto__,1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_malformed : accepted "let hit /w(w)/d.exec(\"www\");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);" = false := by kernel_rfl

theorem excluded_no_claim : accepted "let hit=/w(w)/d.exec(\"www\");let spans=hit.indices;" = false := by kernel_rfl

end JsProof.Test262.RegExpIndexView.Boundary

#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_wrong_array
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_wrong_capture
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_middle
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_raw_v
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_duplicate_flag
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_prototype_escape
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_malformed
#print axioms JsProof.Test262.RegExpIndexView.Boundary.excluded_no_claim
