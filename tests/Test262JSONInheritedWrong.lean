import Test262JSONInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONInherited.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONInherited.lexAll s | none
  let c ← JSONInherited.parse ts
  return JSONInherited.check c

theorem old_value : checked r#"Object.prototype.y=44; var src='{"x":1,"y":8}'; var result=JSON.parse(src,function(k,v){ if(k==='x'){assert(delete this.y);} return v; }); assert(delete Object.prototype.y); assert(result.hasOwnProperty('y')); assert.sameValue(result.y, 8);"# = some false := by kernel_rfl
theorem array_hole : checked r#"Array.prototype[1]=true; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[1]);} return v; }); assert(delete Array.prototype[1]); assert(result.hasOwnProperty('1')); assert.sameValue(result[1], undefined);"# = some false := by kernel_rfl
theorem wrong_zero : checked r#"Array.prototype[1]=-0; var src='[0,8]'; var result=JSON.parse(src,function(k,v){ if(k==='0'){assert(delete this[1]);} return v; }); assert(delete Array.prototype[1]); assert(result.hasOwnProperty('1')); assert.sameValue(result[1], 0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONInherited.Wrong.old_value
#print axioms JsProof.Test262.JSONInherited.Wrong.array_hole
#print axioms JsProof.Test262.JSONInherited.Wrong.wrong_zero

end JsProof.Test262.JSONInherited.Wrong
