import Test262StringMatchGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatchGroups.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMatchGroups.lexAll s | none
  let c ← StringMatchGroups.parse ts
  return StringMatchGroups.check c

theorem source_order : checked r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['b','m']);"# = some false := by kernel_rfl
theorem wrong_range : checked r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/d; const a='p'.match(rx); assert.compareArray(a.indices.groups.m,[1,2]); assert.sameValue(a.indices.groups.b,undefined);"# = some false := by kernel_rfl
theorem stale_capture : checked r#"const rx=/(?:(?:(?<i>k)|(?<i>l)|m)\k<i>){2}/d; const answer='kkll'.match(rx); assert.sameValue(answer.indices.groups.i,undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringMatchGroups.Wrong.source_order
#print axioms JsProof.Test262.StringMatchGroups.Wrong.wrong_range
#print axioms JsProof.Test262.StringMatchGroups.Wrong.stale_capture

end JsProof.Test262.StringMatchGroups.Wrong
