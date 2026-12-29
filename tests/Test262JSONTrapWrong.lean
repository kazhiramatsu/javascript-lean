import Test262JSONTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONTrap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONTrap.lexAll s | none
  let c ← JSONTrap.parse ts
  return JSONTrap.check c

theorem empty_target : checked r#"var inj=new Proxy([],{deleteProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some false := by kernel_rfl
theorem trap_mismatch : checked r#"var inj=new Proxy({},{ownKeys:function(){throw new Test262Error();}}); assert.throws(TypeError,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = some false := by kernel_rfl
theorem untaken_branch : checked r#"var inj=new Proxy([9],{defineProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(_,x){ if(x==='other'){this[2]=inj;}return x;});});"# = some false := by kernel_rfl
theorem wrong_count : checked r#"var r=Proxy.revocable({},{}); var seen=0; r.revoke();assert.throws(TypeError, function(){JSON.parse('[7,8,9]',function(){this[2]=r.proxy; seen+=1;});});assert.sameValue(seen,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONTrap.Wrong.empty_target
#print axioms JsProof.Test262.JSONTrap.Wrong.trap_mismatch
#print axioms JsProof.Test262.JSONTrap.Wrong.untaken_branch
#print axioms JsProof.Test262.JSONTrap.Wrong.wrong_count

end JsProof.Test262.JSONTrap.Wrong
