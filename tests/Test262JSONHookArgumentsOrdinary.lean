import Test262JSONHookArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONHookArguments.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONHookArguments.lexAll s | none
  let c ← JSONHookArguments.parse ts
  return JSONHookArguments.check c

theorem again : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = some true := by kernel_rfl
theorem root : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify(x),undefined);assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'');"# = some true := by kernel_rfl
theorem survives : checked r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify(x),undefined);assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'');assert.sameValue(JSON.stringify([1]),'[1]');assert.sameValue(n,1);assert.sameValue(got,x);assert.sameValue(slot,'');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONHookArguments.Ordinary.again
#print axioms JsProof.Test262.JSONHookArguments.Ordinary.root
#print axioms JsProof.Test262.JSONHookArguments.Ordinary.survives

end JsProof.Test262.JSONHookArguments.Ordinary
