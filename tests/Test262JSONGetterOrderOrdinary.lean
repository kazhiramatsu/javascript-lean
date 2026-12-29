import Test262JSONGetterOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetterOrder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONGetterOrder.lexAll s | none
  let c ← JSONGetterOrder.parse ts
  return JSONGetterOrder.check c

theorem add : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.newKey=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = some true := by kernel_rfl
theorem duplicates : checked r#"var n=0;var obj={get x(){n+=1;return 8;},};assert.sameValue(JSON.stringify(obj,['x','x','x']),'{"x":8}');assert.sameValue(n,1);"# = some true := by kernel_rfl
theorem live_write : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.later=6;return 7;}});rec.later=0;var s=JSON.stringify(rec);var want='{"a":4,"z":5,"h":7,"later":6}';assert.sameValue(s,want);"# = some true := by kernel_rfl
theorem hidden : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:false,get:function(){rec.late=6;return 7;}});var s=JSON.stringify(rec);var want='{"a":4,"z":5}';assert.sameValue(s,want);"# = some true := by kernel_rfl
theorem explicit : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:false,get:function(){rec.late=6;return 7;}});var s=JSON.stringify(rec,['h','late']);var want='{"h":7,"late":6}';assert.sameValue(s,want);"# = some true := by kernel_rfl
theorem special : checked r#"var n=0;var obj={get toJSON(){n+=1;return 8;},};assert.sameValue(JSON.stringify(obj),'{"toJSON":8}');assert.sameValue(n,2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.add
#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.duplicates
#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.live_write
#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.hidden
#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.explicit
#print axioms JsProof.Test262.JSONGetterOrder.Ordinary.special

end JsProof.Test262.JSONGetterOrder.Ordinary
