import Test262DateFieldThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFieldThrow.lexAll s | none
  let c ← DateFieldThrow.parse ts
  return DateFieldThrow.check c

theorem utc_fallback : checked r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,9,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 5;}};
var args=[[Infinity,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.apply(null,args[i]);},i);"# = some false := by kernel_rfl
theorem constructor_fallback : checked r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,9,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 5;}};
var funcs=[function(){new Date(bad);},];
for(var i=0,len=funcs.length;i<len;i++)expectThrowTypeError(funcs[i]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldThrow.Wrong.utc_fallback
#print axioms JsProof.Test262.DateFieldThrow.Wrong.constructor_fallback

end JsProof.Test262.DateFieldThrow.Wrong
