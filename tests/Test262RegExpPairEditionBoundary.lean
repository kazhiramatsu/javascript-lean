import Test262RegExpPairEdition
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPairEdition.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_both : accepted "var rx=/./guv; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_neither : accepted "var rx=/./gy; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var rx=/./guu; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_unstated : accepted "var rx=/./u; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var rx=/./gu; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var rx=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_binding : accepted "var rx=/./gu; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(other); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_redeclared : accepted "var rx=/./yv; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);var rx=/./yv; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_wrong_field : accepted "var rx=/(.)/yud; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(arr.index,1); assert.sameValue(arr.indices.length,2); assert.compareArray(arr.ranges[0],[1,3],\"whole\"); assert.compareArray(arr.indices[1],[1,3]);" = false := by kernel_rfl

theorem excluded_trailer : accepted "var rx=/./gu; var txt=\"t\\uD87E\\uDC23!\"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],\"\\uD87E\\uDC23\"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3); arr.hacked = true;" = false := by kernel_rfl

end JsProof.Test262.RegExpPairEdition.Boundary

#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_both
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_neither
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_unstated
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_redeclared
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.RegExpPairEdition.Boundary.excluded_trailer
