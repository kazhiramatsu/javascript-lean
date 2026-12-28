import Test262ArrayShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayShadow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayShadow.lexAll s | none
  let c ← ArrayShadow.parse ts
  return ArrayShadow.check c

theorem bad_length : checked r#"var row=[8,9,10,11];Array.prototype[3]=30;Object.defineProperty(row,1,{configurable:false});assert.throws(TypeError,function(){Object.defineProperties(row,{length:{value:0,writable:false}});Array.prototype[3]=40;});assert.sameValue(row.length,4);"# = some false := by kernel_rfl
theorem late_write : checked r#"var row=[8,9,10,11];Array.prototype[3]=30;Object.defineProperty(row,1,{configurable:false});assert.throws(TypeError,function(){Object.defineProperties(row,{length:{value:0,writable:false}});Array.prototype[3]=40;});assert.sameValue(Array.prototype[3],40);"# = some false := by kernel_rfl
theorem bad_presence : checked r#"var list=[];Object.preventExtensions(list);assert.throws(TypeError,function(){var attrs={value:"z"}; Object.defineProperty(list,2,attrs);});assert(list.hasOwnProperty("2"));"# = some false := by kernel_rfl
theorem assume_rollback : checked r#"var row=[];Object.defineProperty(row,3,{value:8});assert.throws(TypeError,function(){Object.defineProperties(row,{"3":{value:7},"1":{value:4}});});assert.sameValue(row.hasOwnProperty(1),false);"# = some false := by kernel_rfl
theorem early_commit : checked r#"var row=[];assert.throws(TypeError,function(){Object.defineProperties(row,{1:{value:5},2:{get:1}});});assert.sameValue(row.length,2);"# = some false := by kernel_rfl
theorem absent_shadow : checked r#"Object.defineProperty(Array.prototype,"2",{get:function(){return 13;},configurable:true});var row=[6,,4];assert.sameValue(row[2],13);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayShadow.Wrong.bad_length
#print axioms JsProof.Test262.ArrayShadow.Wrong.late_write
#print axioms JsProof.Test262.ArrayShadow.Wrong.bad_presence
#print axioms JsProof.Test262.ArrayShadow.Wrong.assume_rollback
#print axioms JsProof.Test262.ArrayShadow.Wrong.early_commit
#print axioms JsProof.Test262.ArrayShadow.Wrong.absent_shadow

end JsProof.Test262.ArrayShadow.Wrong
