import Test262JSONTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONTrap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONTrap.lexAll s | return false
  return (JSONTrap.parse ts).isSome

theorem excluded_bad_capture : admitted r#"var bad={valueOf:function(){throw new Test262Error();}}; var inj=new Proxy([false],{get:function(_,field){ if(field==='length'){return other;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var bad={valueOf:function(){throw new Test262Error();}}; var inj=new Proxy([false],{get:function(bad,field){ if(field==='length'){return bad;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_read_property : admitted r#"var bad={valueOf:function(){throw new Test262Error();}}; var inj=new Proxy([false],{get:function(_,field){ if(field==='size'){return bad;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_line_throw : admitted r#"var bad={valueOf:function(){throw
new Test262Error();}}; var inj=new Proxy([false],{get:function(_,field){ if(field==='length'){return bad;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_revocation : admitted r#"var r=Proxy.revocable({},{}); var seen=0; assert.throws(TypeError, function(){JSON.parse('[7,8,9]',function(){this[2]=r.proxy; seen+=1;});});assert.sameValue(seen,2);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var inj=new Proxy({z:true},{getOwnPropertyDescriptor:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var inj=new Proxy({__proto__:null},{deleteProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_extra_name : admitted r#"var bad={valueOf:function(){throw new Test262Error();}}; var Proxy=new Proxy([false],{get:function(_,field){ if(field==='length'){return bad;} }}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl
theorem excluded_fallthrough : admitted r#"var inj=new Proxy([false],{defineProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(_,x){ if(x==='tap'){this[2]=inj;}});});"# = false := by kernel_rfl
theorem excluded_operator_key : admitted r#"var inj=new Proxy({/:null},{deleteProperty:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){JSON.parse('["tap",3,9]',function(){this[2]=inj;});});"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_bad_capture
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_read_property
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_line_throw
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_revocation
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_getter
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_proto
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_extra_name
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_fallthrough
#print axioms JsProof.Test262.JSONTrap.Boundary.excluded_operator_key

end JsProof.Test262.JSONTrap.Boundary
