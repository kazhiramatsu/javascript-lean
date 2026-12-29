import Test262JSONLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONLocked.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONLocked.lexAll s | none
  let c ← JSONLocked.parse ts
  return JSONLocked.check c

theorem own_denied : checked r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = some true := by kernel_rfl
theorem array_delete : checked r#"var input='[9,7]'; var output=JSON.parse(input,function(k,v){ if(k==='0'){Object.defineProperty(this,'1',{configurable:false});} if(k==='1') return; return v; }); assert(output.hasOwnProperty('1')); assert.sameValue(output[1], 7);"# = some true := by kernel_rfl
theorem own_void : checked r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return undefined; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = some true := by kernel_rfl
theorem array_string : checked r#"var input='[9,7]'; var output=JSON.parse(input,function(k,v){ if(k==='0'){Object.defineProperty(this,'1',{configurable:false});} if(k==='1') return 'hi'; return v; }); assert(output.hasOwnProperty('1')); assert.sameValue(output[1], 7);"# = some true := by kernel_rfl
theorem lock_same : checked r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='y'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONLocked.Ordinary.own_denied
#print axioms JsProof.Test262.JSONLocked.Ordinary.array_delete
#print axioms JsProof.Test262.JSONLocked.Ordinary.own_void
#print axioms JsProof.Test262.JSONLocked.Ordinary.array_string
#print axioms JsProof.Test262.JSONLocked.Ordinary.lock_same

end JsProof.Test262.JSONLocked.Ordinary
