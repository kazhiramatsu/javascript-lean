import Test262JSONInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONInherited.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONInherited.lexAll s | return false
  return (JSONInherited.parse ts).isSome

theorem excluded_different_field : admitted r#"Object.prototype.y=42; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.z);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 42);"# = false := by kernel_rfl
theorem excluded_reserved_member : admitted r#"Object.prototype.valueOf=42; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.valueOf);} return v; }); assert(delete Object.prototype.valueOf); assert(result.hasOwnProperty('y')); assert.sameValue(result.valueOf, 42);"# = false := by kernel_rfl
theorem excluded_changed_receiver : admitted r#"Object.prototype.y=42; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete result.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 42);"# = false := by kernel_rfl
theorem excluded_rebind : admitted r#"Object.prototype.y=42; var JSON='{"x":1,"y":8}'; var result=JSON.parse(JSON,function(k,v){ if(k==='x'){assert(delete this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 42);"# = false := by kernel_rfl
theorem excluded_not_deleted : admitted r#"Object.prototype.y=42; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 42);"# = false := by kernel_rfl
theorem excluded_wrong_cleanup : admitted r#"Array.prototype[1]=17; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[1]);} return v; }); assert(delete Object.prototype[1]); assert(result.hasOwnProperty('1')); assert.sameValue(result[1], 17);"# = false := by kernel_rfl
theorem excluded_over_limit : admitted r#"Array.prototype[4101]=17; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[4101]);} return v; }); assert(delete Array.prototype[4101]); assert(result.hasOwnProperty('1')); assert.sameValue(result[4101], 17);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_different_field
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_reserved_member
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_changed_receiver
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_rebind
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_not_deleted
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_wrong_cleanup
#print axioms JsProof.Test262.JSONInherited.Boundary.excluded_over_limit

end JsProof.Test262.JSONInherited.Boundary
