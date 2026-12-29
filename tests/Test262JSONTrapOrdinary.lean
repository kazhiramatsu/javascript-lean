import Test262JSONTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONTrap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONTrap.lexAll s | none
  let c ← JSONTrap.parse ts
  return JSONTrap.check c

theorem abrupt_coercion : checked r#"var bad={valueOf:function(){throw new Test262Error();}}; var inj=new Proxy([false],{get:function(_,field){ if(field==='length'){return bad;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some true := by kernel_rfl
theorem revocation_count : checked r#"var r=Proxy.revocable({},{}); var seen=0; r.revoke();assert.throws(TypeError, function(){JSON.parse('[7,8,9]',function(){this[2]=r.proxy; seen+=1;});});assert.sameValue(seen,2);"# = some true := by kernel_rfl
theorem length_lookup : checked r#"var inj=new Proxy([],{get:function(_,field){ if(field==='length'){throw new Test262Error();} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some true := by kernel_rfl
theorem array_grows : checked r#"var inj=new Proxy([false],{deleteProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some true := by kernel_rfl
theorem record_delete : checked r#"var inj=new Proxy({x:null},{deleteProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some true := by kernel_rfl
theorem array_define : checked r#"var inj=new Proxy([false],{defineProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(_,x){ if(x==='tap'){this[2]=inj;}return x;});});"# = some true := by kernel_rfl
theorem record_define : checked r#"var inj=new Proxy({0:1},{defineProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(_,x){ if(x==='tap'){this[2]=inj;}return x;});});"# = some true := by kernel_rfl
theorem stop_enumeration : checked r#"var inj=new Proxy({z:true},{ownKeys:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONTrap.Ordinary.abrupt_coercion
#print axioms JsProof.Test262.JSONTrap.Ordinary.revocation_count
#print axioms JsProof.Test262.JSONTrap.Ordinary.length_lookup
#print axioms JsProof.Test262.JSONTrap.Ordinary.array_grows
#print axioms JsProof.Test262.JSONTrap.Ordinary.record_delete
#print axioms JsProof.Test262.JSONTrap.Ordinary.array_define
#print axioms JsProof.Test262.JSONTrap.Ordinary.record_define
#print axioms JsProof.Test262.JSONTrap.Ordinary.stop_enumeration

end JsProof.Test262.JSONTrap.Ordinary
