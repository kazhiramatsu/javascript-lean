import Test262IteratorNestedResume
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorNestedResume.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorNestedResume.lexAll s | none
  let c ← IteratorNestedResume.parse ts
  return IteratorNestedResume.check c

theorem early_flag : checked r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(y==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,true);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = some false := by kernel_rfl
theorem lost_flag : checked r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(y==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,false);assert.sameValue(a.value,7);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = some false := by kernel_rfl
theorem closed : checked r#"const ops=[[p=>p.map,x=>x],];for(const op of ops){const s=[5,7].values();const f=op[0](s);let it;let seen=false;it=f.call(s,y=>{if(y==7){seen=true;assert.throws(TypeError,()=>it.next());}return op[1](y);});let a=it.next();assert.sameValue(a.value,5);assert.sameValue(a.done,false);assert.sameValue(seen,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,false);a=it.next();assert.sameValue(seen,true);assert.sameValue(a.value,undefined);assert.sameValue(a.done,true);}"# = some false := by kernel_rfl
theorem no_value : checked r#"const ops=[p=>p.map,];for(const op of ops){const s=[].values();const f=op(s);let it;it=f.call(s,y=>it.next());assert.throws(TypeError,()=>it.next());}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorNestedResume.Wrong.early_flag
#print axioms JsProof.Test262.IteratorNestedResume.Wrong.lost_flag
#print axioms JsProof.Test262.IteratorNestedResume.Wrong.closed
#print axioms JsProof.Test262.IteratorNestedResume.Wrong.no_value

end JsProof.Test262.IteratorNestedResume.Wrong
