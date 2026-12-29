import Test262ErrorCreateCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorCreateCopy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ErrorCreateCopy.lexAll s | none
  let c ← ErrorCreateCopy.parse ts
  return ErrorCreateCopy.check c

theorem assigned : checked r#"var source=new Error("host");(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:true} });source.edge={value:26,enumerable:true};var made=Object.create({},source);assert(made.hasOwnProperty("edge"));"# = some true := by kernel_rfl
theorem probe_owner : checked r#"var source=new Error("host");var tracked=false;(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:true} });Object.defineProperty(source,"edge",{get:function(){tracked=this instanceof Error;return {};},enumerable:true});var made=Object.create({},source);assert(tracked);assert(made.hasOwnProperty("edge"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ErrorCreateCopy.Ordinary.assigned
#print axioms JsProof.Test262.ErrorCreateCopy.Ordinary.probe_owner

end JsProof.Test262.ErrorCreateCopy.Ordinary
