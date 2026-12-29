import Test262JSONHookArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONHookArguments.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONHookArguments.lexAll s | none
  let c ← JSONHookArguments.parse ts
  return JSONHookArguments.check c

theorem wrong_count : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'1');"# = some false := by kernel_rfl
theorem wrong_key : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify({field:x}),'{}');assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'x');"# = some false := by kernel_rfl
theorem wrong_root : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify(x),'null');assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONHookArguments.Wrong.wrong_count
#print axioms JsProof.Test262.JSONHookArguments.Wrong.wrong_key
#print axioms JsProof.Test262.JSONHookArguments.Wrong.wrong_root

end JsProof.Test262.JSONHookArguments.Wrong
