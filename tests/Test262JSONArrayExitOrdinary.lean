import Test262JSONArrayExit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONArrayExit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONArrayExit.lexAll s | none
  let c ← JSONArrayExit.parse ts
  return JSONArrayExit.check c

theorem chain : checked r#"var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([p]);});var scalar={valueOf:function(){throw new Test262Error();},};var q=new Proxy([],{get:function(t,k){if(k==='length'){return scalar;}},});assert.throws(Test262Error,function(){JSON.stringify({},q);});var v=new Array(2);Object.defineProperty(v,'1',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify({field:v});});"# = some true := by kernel_rfl
theorem primitive : checked r#"var scalar={valueOf:function(){throw new Test262Error();},};var lens=new Proxy([],{get:function(t,k){if(k==='length'){return scalar;}},});assert.throws(Test262Error,function(){JSON.stringify(lens);});"# = some true := by kernel_rfl
theorem extend : checked r#"var list=new Array(0);Object.defineProperty(list,'2',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify(null,list);});"# = some true := by kernel_rfl
theorem setup : checked r#"var items=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([],items);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONArrayExit.Ordinary.chain
#print axioms JsProof.Test262.JSONArrayExit.Ordinary.primitive
#print axioms JsProof.Test262.JSONArrayExit.Ordinary.extend
#print axioms JsProof.Test262.JSONArrayExit.Ordinary.setup

end JsProof.Test262.JSONArrayExit.Ordinary
