import Test262RegExpLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLocked.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLocked.lexAll s | none
  let c ← RegExpLocked.parse ts
  return RegExpLocked.check c

theorem wrong_index : checked r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,2);verifyProperty(ex,'lastIndex',{writable:true,enumerable:false,configurable:false,});"# = some false := by kernel_rfl
theorem fixed : checked r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,0);verifyProperty(ex,'lastIndex',{writable:false,enumerable:false,configurable:false,});"# = some false := by kernel_rfl
theorem exposed : checked r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,0);verifyProperty(ex,'lastIndex',{writable:true,enumerable:true,configurable:false,});"# = some false := by kernel_rfl
theorem changed : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");var saved=RegExp.prototype;verifyNotWritable(RegExp,"prototype",null,function(){return "x";});assert.notSameValue(RegExp.prototype,saved);"# = some false := by kernel_rfl
theorem no_property : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),false,"still around");verifyNotConfigurable(RegExp,"prototype");try{assert.sameValue(delete RegExp.prototype,false);}catch(oops){if(oops instanceof Test262Error){throw oops;} assert(oops instanceof TypeError);}if(RegExp.hasOwnProperty('prototype')!==true){throw new Test262Error("gone");}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLocked.Wrong.wrong_index
#print axioms JsProof.Test262.RegExpLocked.Wrong.fixed
#print axioms JsProof.Test262.RegExpLocked.Wrong.exposed
#print axioms JsProof.Test262.RegExpLocked.Wrong.changed
#print axioms JsProof.Test262.RegExpLocked.Wrong.no_property

end JsProof.Test262.RegExpLocked.Wrong
