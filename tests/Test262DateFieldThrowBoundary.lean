import Test262DateFieldThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateFieldThrow.lexAll s | return false
  return (DateFieldThrow.parse ts).isSome

theorem excluded_extra_site : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.call(null,args[i]);},i);"# = false := by kernel_rfl
theorem excluded_changed_index : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.apply(null,args[0]);},i);"# = false := by kernel_rfl
theorem excluded_throw_break : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw
9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.apply(null,args[i]);},i);"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i
++)expectThrowTypeError(function(){Date.UTC.apply(null,args[i]);},i);"# = false := by kernel_rfl
theorem excluded_not_adjacent : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var funcs=[function(){new Date(bad);},function(){new Date(Infinity,bad);},function(){new Date(2,5,1,7,9,NaN,bad);},];
for(var i=0,len=funcs.length;i<len;i+ +)expectThrowTypeError(funcs[i]);"# = false := by kernel_rfl
theorem excluded_eighth : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var funcs=[function(){new Date(1,2,3,4,5,6,7,bad);},];
for(var i=0,len=funcs.length;i<len;i++)expectThrowTypeError(funcs[i]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad={toString:function(){throw 9;},valueOf:function(){throw 4;}};
var funcs=[function(){new Date(bad);},function(){new Date(Infinity,bad);},function(){new Date(2,5,1,7,9,NaN,bad);},];
for(var i=0,len=funcs.length;i<len;i++)expectThrowTypeError(funcs[i]);var Date;"# = false := by kernel_rfl
theorem excluded_greater : admitted r#"function expectThrowTypeError(f,i){ try { f(); throw new Error('must stop'); } catch(e) {assert.sameValue(e,4,'case '+i+' number '+e);} }
var bad>{toString:function(){throw 9;},valueOf:function(){throw 4;}};
var args=[[bad],[NaN,bad]];
for(var i=0,len=args.length;i<len;i++)expectThrowTypeError(function(){Date.UTC.apply(null,args[i]);},i);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_extra_site
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_changed_index
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_throw_break
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_postfix
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_not_adjacent
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_eighth
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateFieldThrow.Boundary.excluded_greater

end JsProof.Test262.DateFieldThrow.Boundary
