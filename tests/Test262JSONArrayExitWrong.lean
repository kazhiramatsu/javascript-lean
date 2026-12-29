import Test262JSONArrayExit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONArrayExit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONArrayExit.lexAll s | none
  let c ← JSONArrayExit.parse ts
  return JSONArrayExit.check c

theorem length_wrong : checked r#"var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(TypeError,function(){JSON.stringify([p]);});"# = some false := by kernel_rfl
theorem convert_wrong : checked r#"var scalar={valueOf:function(){throw new Test262Error();},};var q=new Proxy([],{get:function(t,k){if(k==='length'){return scalar;}},});assert.throws(TypeError,function(){JSON.stringify({},q);});"# = some false := by kernel_rfl
theorem element_wrong : checked r#"var v=new Array(2);Object.defineProperty(v,'1',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){JSON.stringify({field:v});});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONArrayExit.Wrong.length_wrong
#print axioms JsProof.Test262.JSONArrayExit.Wrong.convert_wrong
#print axioms JsProof.Test262.JSONArrayExit.Wrong.element_wrong

end JsProof.Test262.JSONArrayExit.Wrong
