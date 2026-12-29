import Test262JSONLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONLocked.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONLocked.lexAll s | none
  let c ← JSONLocked.parse ts
  return JSONLocked.check c

theorem unexpected_removal : checked r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, undefined);"# = some false := by kernel_rfl
theorem lost_update : checked r#"var input='[9,7]'; var output=JSON.parse(input,function(k,v){ if(k==='0'){Object.defineProperty(this,'1',{configurable:false});} if(k==='1') return 99; return v; }); assert(output.hasOwnProperty('1')); assert.sameValue(output[1], 99);"# = some false := by kernel_rfl
theorem mistaken_same : checked r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 23);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONLocked.Wrong.unexpected_removal
#print axioms JsProof.Test262.JSONLocked.Wrong.lost_update
#print axioms JsProof.Test262.JSONLocked.Wrong.mistaken_same

end JsProof.Test262.JSONLocked.Wrong
