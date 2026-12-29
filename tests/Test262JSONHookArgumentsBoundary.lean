import Test262JSONHookArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONHookArguments.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONHookArguments.lexAll s | return false
  return (JSONHookArguments.parse ts).isSome

theorem excluded_capture : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=x;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=x;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var n=0;var got,slot;var x={toJSON:function(got){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var n=0;var got,got;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_reference : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,slot]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_localCall : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,foo()]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_side : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;foo();got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var n=0;var got,slot;var x={toJSON:function(p){n+=1;got=this;slot=p;},};assert.sameValue(JSON.stringify([x,x]),'[null,null]');assert.sameValue(n,2);assert.sameValue(got,x);assert.sameValue(slot,'1');assert.sameValue(JSON.stringify({y:x}),'{}');assert.sameValue(n,3);assert.sameValue(got,x);assert.sameValue(slot,'y');more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_capture
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_other
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_duplicate
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_reference
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_localCall
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_side
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_empty
#print axioms JsProof.Test262.JSONHookArguments.Boundary.excluded_extra

end JsProof.Test262.JSONHookArguments.Boundary
