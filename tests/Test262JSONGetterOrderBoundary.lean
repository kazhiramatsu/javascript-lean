import Test262JSONGetterOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetterOrder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONGetterOrder.lexAll s | return false
  return (JSONGetterOrder.parse ts).isSome

theorem excluded_side_effect : admitted r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.newKey=6;more();return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.newKey=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var rec='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.__proto__=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){wrong.newKey=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = false := by kernel_rfl
theorem excluded_op : admitted r#"var rec={a:4,z:5};Object.defineProperty(rec,'h',{enumerable:true,get:function(){rec.>=6;return 7;}});delete rec.a;rec[3]=0;rec[1]=1;rec.a=9;var s=JSON.stringify(rec);var want='{"1":1,"3":0,"z":5,"h":7,"a":9}';assert.sameValue(s,want);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var n=0;var obj={get x(){n+=1;return
8;},};assert.sameValue(JSON.stringify(obj,['x','x','x']),'{"x":8}');assert.sameValue(n,1);"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"var n=0;var obj={get x(){n+=2;return 8;},};assert.sameValue(JSON.stringify(obj,['x','x','x']),'{"x":8}');assert.sameValue(n,1);"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"var n=0;var obj={get x(){x+=1;return 8;},};assert.sameValue(JSON.stringify(obj,['x','x','x']),'{"x":8}');assert.sameValue(n,1);"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"var n=0;var obj={get x(){n+=1;return 8;},};assert.sameValue(JSON.stringify(obj,['x','x','x']),'{"x":8}');assert.sameValue(n,1);fail();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_side_effect
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_reserved
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_alias
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_op
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_line
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_unsupported
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_binding
#print axioms JsProof.Test262.JSONGetterOrder.Boundary.excluded_injected

end JsProof.Test262.JSONGetterOrder.Boundary
