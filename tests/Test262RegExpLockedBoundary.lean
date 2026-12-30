import Test262RegExpLocked
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLocked.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLocked.lexAll s | return false
  return (RegExpLocked.parse ts).isSome

theorem excluded_shadow : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");var RegExp=RegExp.prototype;verifyNotWritable(RegExp,"prototype",null,function(){return "x";});assert.sameValue(RegExp.prototype,RegExp);"# = false := by kernel_rfl
theorem excluded_lookup : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");var saved=RegExp.prototype;verifyNotWritable(RegExp,"prototype",null,function(){return "x";});assert.sameValue(RegExp.prototype,changed);"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");var saved=RegExp.prototype;verifyNotWritable(RegExp,"prototype",null,function(){return x();});assert.sameValue(RegExp.prototype,saved);"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var ex=new RegExp("");assert.sameValue(ex.source,0);verifyProperty(ex,'lastIndex',{writable:true,enumerable:false,configurable:false,});"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,0);verifyProperty(ex,'lastIndexX',{writable:true,enumerable:false,configurable:false,});"# = false := by kernel_rfl
theorem excluded_untracked : admitted r#"var ex=new RegExp("");assert.sameValue(ex.lastIndex,0);verifyProperty(ex,'lastIndex',{writable:true,enumerable:false,configurable:false,});go();"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");verifyNotConfigurable(RegExp,"prototype");try{assert.sameValue(delete RegExp.prototype,false);}catch(oops){if(oops instanceof Test262Error){throw
oops;} assert(oops instanceof TypeError);}if(RegExp.hasOwnProperty('prototype')!==true){throw new Test262Error("gone");}"# = false := by kernel_rfl
theorem excluded_error : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");verifyNotConfigurable(RegExp,"prototype");try{assert.sameValue(delete RegExp.prototype,false);}catch(oops){if(oops instanceof Test262Error){throw oops;} assert(oops instanceof Error);}if(RegExp.hasOwnProperty('prototype')!==true){throw new Test262Error("gone");}"# = false := by kernel_rfl
theorem excluded_wrongkey : admitted r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true,"still around");verifyNotConfigurable(RegExp,"prototype");try{assert.sameValue(delete RegExp.source,false);}catch(oops){if(oops instanceof Test262Error){throw oops;} assert(oops instanceof TypeError);}if(RegExp.hasOwnProperty('prototype')!==true){throw new Test262Error("gone");}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_lookup
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_escaped
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_untracked
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_error
#print axioms JsProof.Test262.RegExpLocked.Boundary.excluded_wrongkey

end JsProof.Test262.RegExpLocked.Boundary
