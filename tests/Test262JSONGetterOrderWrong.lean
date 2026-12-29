import Test262JSONGetterOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetterOrder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONGetterOrder.lexAll s | none
  let c ← JSONGetterOrder.parse ts
  return JSONGetterOrder.check c

theorem extra : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.newKey=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9,"newKey":6}';assert.sameValue(s,want);"# = some false := by kernel_rfl
theorem repeatedKey : checked r#"var n=0;var obj={get x(){n+=1;return 8;},};assert.sameValue(JSON.stringify(obj,['x','x']),'{"x":8}');assert.sameValue(n,2);"# = some false := by kernel_rfl
theorem stale : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.later=6;return 7;}});rec.later=0;var s=JSON.stringify(rec);var want='{"a":4,"z":5,"h":7,"later":0}';assert.sameValue(s,want);"# = some false := by kernel_rfl
theorem numeric : checked r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.newKey=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"3":0,"1":1,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONGetterOrder.Wrong.extra
#print axioms JsProof.Test262.JSONGetterOrder.Wrong.repeatedKey
#print axioms JsProof.Test262.JSONGetterOrder.Wrong.stale
#print axioms JsProof.Test262.JSONGetterOrder.Wrong.numeric

end JsProof.Test262.JSONGetterOrder.Wrong
