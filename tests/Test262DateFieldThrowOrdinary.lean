import Test262DateFieldThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldThrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFieldThrow.lexAll s | none
  let c ← DateFieldThrow.parse ts
  return DateFieldThrow.check c

theorem utc_prefix : checked r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.apply(null,args[i]);},i);"# = some true := by kernel_rfl
theorem construct_prefix : checked r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var funcs=[function(){new Date(bad);},function(){new Date(Infinity,bad);},function(){new Date(2,5,1,7,9,NaN,bad);},];
for(var i=0,len=funcs.length;i<len;i++)expectThrowTypeError(funcs[i]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateFieldThrow.Ordinary.utc_prefix
#print axioms JsProof.Test262.DateFieldThrow.Ordinary.construct_prefix

end JsProof.Test262.DateFieldThrow.Ordinary
