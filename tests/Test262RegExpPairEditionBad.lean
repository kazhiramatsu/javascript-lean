import Test262RegExpPairEdition
import Test262Reflexivity

/-! Authored dual-edition controls. True requires a witnessed
ES2025 SameValue mismatch and agreement with tc39/ecma262#4111. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPairEdition.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_indices : checked r#"var rx=/(.)/yud; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(arr.index,1); assert.sameValue(arr.indices.length,2); assert.compareArray(arr.indices[0],[1,3],"whole"); assert.compareArray(arr.indices[1],[2,3]);"# = some false := by kernel_rfl

theorem bad_legacy : checked r#"var rx=/./gu; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(arr[0],'\uDC23');"# = some false := by kernel_rfl

theorem bad_cursor : checked r#"var rx=/./gu; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(rx.lastIndex,3);"# = some false := by kernel_rfl

theorem bad_same : checked r#"var rx=/(.)/yud; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(arr[1],"\uD87E\uDC23");"# = some false := by kernel_rfl

theorem bad_boundary : checked r#"var rx=/./gu; var txt="t\uD87E\uDC23!"; rx.lastIndex=1; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],"\uD87E\uDC23"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);"# = some false := by kernel_rfl

theorem bad_absent : checked r#"var rx=/./gu; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.sameValue(arr.index,1); assert.sameValue(arr.indices.length,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpPairEdition.Controls

#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_indices
#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_legacy
#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_cursor
#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_same
#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_boundary
#print axioms JsProof.Test262.RegExpPairEdition.Controls.bad_absent
