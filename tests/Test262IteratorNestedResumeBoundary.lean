import Test262IteratorNestedResume
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorNestedResume.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorNestedResume.lexAll s | return false
  return (IteratorNestedResume.parse ts).isSome

theorem excluded_bare : admitted r#"const ops=[p=>p.filter,];for(const op of ops){const s=[2].values();const f=op(s);let it;it=f.call(s,y=>it.next());assert.throws(TypeError,it.next);}"# = false := by kernel_rfl
theorem excluded_wrong_trigger : admitted r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(s==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(y==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[0](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"let sub;function again(t){let other=sub.next();return t;}sub=[8,3].values().map(again);assert.throws(TypeError,()=>sub.next());"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let sub;function again(t){let sub=sub.next();return t;}sub=[8,3].values().map(again);assert.throws(TypeError,sub.next);"# = false := by kernel_rfl
theorem excluded_lost_call : admitted r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(it,y=>{if(y==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(y==7){seen=false;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_bare
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_wrong_trigger
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_arrow
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_lost_call
#print axioms JsProof.Test262.IteratorNestedResume.Boundary.excluded_mismatch

end JsProof.Test262.IteratorNestedResume.Boundary
