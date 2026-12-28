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

theorem direct_middle : checked r#"var rx=/./gu; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],"\uD87E\uDC23"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3);"# = some true := by kernel_rfl

theorem direct_literal : checked r#"var p=/./yv; var inp='🏯'; p.lastIndex=1; var m=p.exec(inp); assert.notSameValue(m,null,'some'); assert.sameValue(m[0],inp);"# = some true := by kernel_rfl

theorem direct_next : checked r#"var rx=/./yv; var txt="t\uD87E\uDC23!"; rx.lastIndex=2; var arr=rx.exec(txt); assert.notSameValue(arr,null); assert.sameValue(arr[0],"\uD87E\uDC23"); assert.sameValue(arr.index,1); assert.sameValue(rx.lastIndex,3); var matcher=/(.)/gvd; var hay="t\uD87E\uDC23!"; matcher.lastIndex=2; var hit=matcher.exec(hay); assert.sameValue(hit.index,1); assert.sameValue(hit.indices.length,2); assert.compareArray(hit.indices[0],[1,3],"whole"); assert.compareArray(hit.indices[1],[1,3]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPairEdition.Controls

#print axioms JsProof.Test262.RegExpPairEdition.Controls.direct_middle
#print axioms JsProof.Test262.RegExpPairEdition.Controls.direct_literal
#print axioms JsProof.Test262.RegExpPairEdition.Controls.direct_next
