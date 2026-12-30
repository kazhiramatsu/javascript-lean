import Test262RegExpLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLocked.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLocked.lexAll s | none
  let c ← RegExpLocked.parse ts
  return RegExpLocked.check c

theorem index_slot : checked r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,0);verifyProperty(ex,'lastIndex',{writable:true,enumerable:false,configurable:false,});"# = some true := by kernel_rfl
theorem prototype_value : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");var saved=RegExp.prototype;verifyNotWritable(RegExp,"prototype",null,function(){return "x";});assert.sameValue(RegExp.prototype,saved);"# = some true := by kernel_rfl
theorem both_modes : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");verifyNotConfigurable(RegExp,"prototype");try{assert.sameValue(delete RegExp.prototype,false);}catch(oops){if(oops instanceof Test262Error){throw oops;} assert(oops instanceof TypeError);}if(RegExp.hasOwnProperty('prototype')!==true){throw new Test262Error("gone");}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLocked.Ordinary.index_slot
#print axioms JsProof.Test262.RegExpLocked.Ordinary.prototype_value
#print axioms JsProof.Test262.RegExpLocked.Ordinary.both_modes

end JsProof.Test262.RegExpLocked.Ordinary
