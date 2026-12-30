import Test262StringMatchGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatchGroups.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMatchGroups.lexAll s | none
  let c ← StringMatchGroups.parse ts
  return StringMatchGroups.check c

theorem named_value : checked r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']);"# = some true := by kernel_rfl
theorem positions : checked r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/d; const a='p'.match(rx); assert.compareArray(a.indices.groups.m,[0,1]); assert.sameValue(a.indices.groups.b,undefined);"# = some true := by kernel_rfl
theorem same_regex : checked r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']); const b='p'.match(rx); assert.sameValue(b.groups.m,'p'); assert.sameValue(b.groups.b,undefined);"# = some true := by kernel_rfl
theorem capture_cleared : checked r#"const rx=/(?:(?:(?<i>k)|(?<i>l)|m)\k<i>){2}/d; const answer='kkm'.match(rx); assert.sameValue(answer.indices.groups.i,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringMatchGroups.Ordinary.named_value
#print axioms JsProof.Test262.StringMatchGroups.Ordinary.positions
#print axioms JsProof.Test262.StringMatchGroups.Ordinary.same_regex
#print axioms JsProof.Test262.StringMatchGroups.Ordinary.capture_cleared

end JsProof.Test262.StringMatchGroups.Ordinary
