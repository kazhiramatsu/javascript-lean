import Test262JSONArrayExit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONArrayExit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONArrayExit.lexAll s | return false
  return (JSONArrayExit.parse ts).isSome

theorem excluded_shadow : admitted r#"var scalar={valueOf:function(){throw new Test262Error();},};var q=new Proxy([],{get:function(scalar,k){if(k==='length'){return scalar;}},});assert.throws(Test262Error,function(){JSON.stringify({},q);});"# = false := by kernel_rfl
theorem excluded_bad_capture : admitted r#"var scalar={valueOf:function(){throw new Test262Error();},};var q=new Proxy([],{get:function(t,k){if(k==='length'){return other;}},});assert.throws(Test262Error,function(){JSON.stringify({},q);});"# = false := by kernel_rfl
theorem excluded_trigger : admitted r#"var p=new Proxy([],{get:function(t,k){if(k==='size'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([p]);});"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([other]);});"# = false := by kernel_rfl
theorem excluded_index_alias : admitted r#"var v=new Array(2);Object.defineProperty(other,'1',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify({field:v});});"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var v=new Array(2);Object.defineProperty(v,'1',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify({__proto__:v});});"# = false := by kernel_rfl
theorem excluded_operator : admitted r#"var v=new Array(2);Object.defineProperty(v,'1',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify({>:v});});"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var v=new Array(2);Object.defineProperty(v,'1',{get:function(){throw
new Test262Error();},});assert.throws(Test262Error,function(){JSON.stringify({field:v});});"# = false := by kernel_rfl
theorem excluded_distinct : admitted r#"var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([p]);});var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([p]);});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var p=new Proxy([],{get:function(t,k){if(k==='length'){throw new Test262Error();}},});assert.throws(Test262Error,function(){JSON.stringify([p]);});more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_bad_capture
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_trigger
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_target
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_index_alias
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_proto
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_operator
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_newline
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_distinct
#print axioms JsProof.Test262.JSONArrayExit.Boundary.excluded_trailing

end JsProof.Test262.JSONArrayExit.Boundary
