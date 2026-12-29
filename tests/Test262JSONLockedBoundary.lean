import Test262JSONLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONLocked.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONLocked.lexAll s | return false
  return (JSONLocked.parse ts).isSome

theorem excluded_wrong_receiver : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(input,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_rename : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='z') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_spec_false : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:true});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_throwing : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') throw 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object='{"x":9,"y":7}'; var output=JSON.parse(Object,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_line_return : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return
23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);"# = false := by kernel_rfl
theorem excluded_postlude : admitted r#"var input='{"x":9,"y":7}'; var output=JSON.parse(input,function(k,v){ if(k==='x'){Object.defineProperty(this,'y',{configurable:false});} if(k==='y') return 23; return v; }); assert(output.hasOwnProperty('y')); assert.sameValue(output.y, 7);output.y=100;"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_rename
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_spec_false
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_throwing
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_line_return
#print axioms JsProof.Test262.JSONLocked.Boundary.excluded_postlude

end JsProof.Test262.JSONLocked.Boundary
