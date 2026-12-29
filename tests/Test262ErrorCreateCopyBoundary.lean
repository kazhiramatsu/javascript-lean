import Test262ErrorCreateCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorCreateCopy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ErrorCreateCopy.lexAll s | return false
  return (ErrorCreateCopy.parse ts).isSome

theorem excluded_shadow : admitted r#"var source=new Error("host");(Object.getOwnPropertyNames(source)).forEach(function(source){ source[source]={value:3,configurable:true} });source.edge={value:26,enumerable:true};var made=Object.create({},source);assert(made.hasOwnProperty("edge"));"# = false := by kernel_rfl
theorem excluded_different : admitted r#"var source=new Error("host");var tracked=false;(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:true} });Object.defineProperty(source,"edge",{get:function(){tracked=this instanceof Error;return {};},enumerable:true});var made=Object.create({},source);assert(tracked);assert(made.hasOwnProperty("stack"));"# = false := by kernel_rfl
theorem excluded_stack : admitted r#"var source=new Error("host");(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:true} });source.stack={value:26,enumerable:true};var made=Object.create({},source);assert(made.hasOwnProperty("stack"));"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var source=new Error("host");var tracked=false;(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:true} });Object.defineProperty(source,"edge",{get:function(){tracked=this instanceof Error;return
{};},enumerable:true});var made=Object.create({},source);assert(tracked);assert(made.hasOwnProperty("edge"));"# = false := by kernel_rfl
theorem excluded_wrong_flags : admitted r#"var source=new Error("host");(Object.getOwnPropertyNames(source)).forEach(function(name){ source[name]={value:3,configurable:false} });source.edge={value:26,enumerable:true};var made=Object.create({},source);assert(made.hasOwnProperty("edge"));"# = false := by kernel_rfl

#print axioms JsProof.Test262.ErrorCreateCopy.Boundary.excluded_shadow
#print axioms JsProof.Test262.ErrorCreateCopy.Boundary.excluded_different
#print axioms JsProof.Test262.ErrorCreateCopy.Boundary.excluded_stack
#print axioms JsProof.Test262.ErrorCreateCopy.Boundary.excluded_missing
#print axioms JsProof.Test262.ErrorCreateCopy.Boundary.excluded_wrong_flags

end JsProof.Test262.ErrorCreateCopy.Boundary
