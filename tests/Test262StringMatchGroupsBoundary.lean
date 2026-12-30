import Test262StringMatchGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatchGroups.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringMatchGroups.lexAll s | return false
  return (StringMatchGroups.parse ts).isSome

theorem excluded_exec : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a=rx.exec('kw'); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(other); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']);"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const rx='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']);"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']); const q=1;"# = false := by kernel_rfl
theorem excluded_global : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/g; const a='kw'.match(rx); assert.sameValue(a.groups.m,'w'); assert.compareArray(Object.keys(a.groups),['m','b']);"# = false := by kernel_rfl
theorem excluded_bad_flag : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='p'.match(rx); assert.compareArray(a.indices.groups.m,[0,1]); assert.sameValue(a.indices.groups.b,undefined);"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/d;"# = false := by kernel_rfl
theorem excluded_no_assert : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/; const a='kw'.match(rx); "# = false := by kernel_rfl
theorem excluded_uncertain : admitted r#"const rx=/(?<m>p)|(?<b>k)(?<m>w)/d; const a='p'.match(rx); assert.compareArray(a.indices.groups.m,[0,1]); assert.sameValue(a.indices.groups.b,null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_exec
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_scope
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_dangling
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_global
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_bad_flag
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_unused
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_no_assert
#print axioms JsProof.Test262.StringMatchGroups.Boundary.excluded_uncertain

end JsProof.Test262.StringMatchGroups.Boundary
