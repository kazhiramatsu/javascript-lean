import Test262JSONInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONInherited.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONInherited.lexAll s | none
  let c ← JSONInherited.parse ts
  return JSONInherited.check c

theorem record_inheritance : checked r#"Object.prototype.y=42; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 42);"# = some true := by kernel_rfl
theorem array_inheritance : checked r#"Array.prototype[1]=17; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[1]);} return v; }); assert(delete Array.prototype[1]); assert(result.hasOwnProperty('1')); assert.sameValue(result[1], 17);"# = some true := by kernel_rfl
theorem inherited_zero : checked r#"Object.prototype.y=-0; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, -0);"# = some true := by kernel_rfl
theorem array_boolean : checked r#"Array.prototype[1]=true; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[1]);} return v; }); assert(delete Array.prototype[1]); assert(result.hasOwnProperty('1')); assert.sameValue(result[1], true);"# = some true := by kernel_rfl
theorem inherited_text : checked r#"Object.prototype.y='abc'; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 'abc');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONInherited.Ordinary.record_inheritance
#print axioms JsProof.Test262.JSONInherited.Ordinary.array_inheritance
#print axioms JsProof.Test262.JSONInherited.Ordinary.inherited_zero
#print axioms JsProof.Test262.JSONInherited.Ordinary.array_boolean
#print axioms JsProof.Test262.JSONInherited.Ordinary.inherited_text

end JsProof.Test262.JSONInherited.Ordinary
