import Test262IteratorPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorPower.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorPower.lexAll s | return false
  return (IteratorPower.parse ts).isSome

theorem excluded_line : admitted r#"const src=[1,2,3].values() const pair=[];for (const y of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);"# = false := by kernel_rfl
theorem excluded_split_star : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base* *2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_arrow : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base\n=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_alias : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base**2)){const rest=it.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_wrong_step : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.done);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_missing : admitted "const src=[1,2].values()\r\nconst pair=[];for (const y of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_index : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[3],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_shadow : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const src of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl
theorem excluded_dynamic : admitted "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base**base)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_line
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_split_star
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_arrow
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_wrong_step
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_missing
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_index
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorPower.Boundary.excluded_dynamic

end JsProof.Test262.IteratorPower.Boundary
