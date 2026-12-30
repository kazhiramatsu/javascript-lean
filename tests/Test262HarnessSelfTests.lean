import Test262HarnessSelf
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessSelf.Examples
open Objects

def accepts (s : String) := ((lex s).toOption.bind parse).any approved

example : accepts "assert(true);assert.notSameValue(3,1);" = true := by kernel_rfl
example : accepts "var obj;obj={};assert.sameValue(obj,obj);assert.notSameValue(obj,{});" = true := by kernel_rfl
example : accepts "assert(typeof Test262Error.thrower==='function');assert(typeof $DONOTEVALUATE==='function');" = true := by kernel_rfl
example : accepts "assert.sameValue(NaN,NaN);assert.notSameValue(-0,0);" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.sameValue(-0,0);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}assert.notSameValue(err.message.indexOf('-0'),-1);}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.notSameValue(NaN,NaN);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert({});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}threw=false;try{assert.throws(TypeError,null);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;var asyncFunProto=Object.getPrototypeOf(async function(){});try{assert.notSameValue(asyncFunProto,asyncFunProto);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(!threw){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "function MyError(){}assert.throws(MyError,function(){throw new MyError();});assert.throws(URIError,function(){throw new URIError();});" = true := by kernel_rfl
example : accepts "var intrinsicTypeError=TypeError;var threw=false;(function(){function TypeError(){}assert.throws(TypeError,function(){throw new TypeError();});try{assert.throws(intrinsicTypeError,function(){throw new TypeError();});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}threw=false;try{assert.throws(TypeError,function(){throw new intrinsicTypeError();});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}})();" = true := by kernel_rfl
example : accepts "var threw=false;var realmGlobal=$262.createRealm().global;try{assert.throws(TypeError,function(){throw new realmGlobal.TypeError();});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws(RangeError,function(){throw new Error();});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws();}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws(function(){});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws(Error,function(){});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws(Error,function(){throw 1;});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.throws(Error,function(){throw null;});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = true := by kernel_rfl
example : accepts "var obj;" = false := by kernel_rfl
example : accepts "assert({});" = false := by kernel_rfl
example : accepts "assert(1);" = false := by kernel_rfl
example : accepts "assert.sameValue({},{});" = false := by kernel_rfl
example : accepts "assert.throws(Error,function(){throw new RangeError();});" = false := by kernel_rfl
example : accepts "assert.throws(Error,function(){throw/*\n*/new Error();});" = false := by kernel_rfl
example : accepts "var threw=false;try{assert(true);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert.sameValue(-0,-0);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}assert.notSameValue(err.message.indexOf('-0'),-1);}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert.sameValue(1,3);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}assert.notSameValue(err.message.indexOf('-0'),-1);}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert.sameValue(0,1);}catch(err){threw=true;if(err.constructor! ==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert(false);}catch(err){threw=false;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert(false);}catch(err){threw=true;if(err.constructor!==TypeError){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;var realmGlobal=$262.createRealm().global;assert.throws(TypeError,function(){throw new realmGlobal.TypeError();});" = false := by kernel_rfl
example : accepts "var intrinsicTypeError=TypeError;var threw=false;(function(){function TypeError(){}assert.throws(intrinsicTypeError,function(){throw new TypeError();});})();" = false := by kernel_rfl
example : accepts "var threw=false;var asyncFunProto=Object.getPrototypeOf(async\nfunction(){});try{assert(asyncFunProto);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "var threw=false;try{assert(false);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}try{assert(false);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error('got '+err.constructor.name+'!');}}if(threw===false){throw new Error('did not fail');}" = false := by kernel_rfl
example : accepts "assert(typeof Test262Error.prototype==='function');" = false := by kernel_rfl
example : accepts "assert(true);runLater();" = false := by kernel_rfl

end JsProof.Test262.HarnessSelf.Examples

#print axioms JsProof.Test262.HarnessSelf.same_iff
#print axioms JsProof.Test262.HarnessSelf.exact_test
#print axioms JsProof.Test262.HarnessSelf.two_fresh
#print axioms JsProof.Test262.HarnessSelf.zeros
#print axioms JsProof.Test262.HarnessSelf.nan
#print axioms JsProof.Test262.HarnessSelf.nativeConstructor
#print axioms JsProof.Test262.HarnessSelf.foreignConstructor
#print axioms JsProof.Test262.HarnessSelf.foreign_names
#print axioms JsProof.Test262.HarnessSelf.fresh_binding
#print axioms JsProof.Test262.HarnessSelf.meets
#print axioms JsProof.Test262.HarnessSelf.asyncNonCallable
#print axioms JsProof.Test262.HarnessSelf.objectFormat
#print axioms JsProof.Test262.HarnessSelf.invocation
#print axioms JsProof.Test262.HarnessSelf.different_constructor
#print axioms JsProof.Test262.HarnessSelf.accepted_constructor
#print axioms JsProof.Test262.HarnessSelf.located
#print axioms JsProof.Test262.HarnessSelf.caught_sound
#print axioms JsProof.Test262.HarnessSelf.step_sound
#print axioms JsProof.Test262.HarnessSelf.execute_sound
#print axioms JsProof.Test262.HarnessSelf.run_sound
#print axioms JsProof.Test262.HarnessSelf.sound
#print axioms JsProof.Test262.HarnessSelf.contiguous

#print axioms JsProof.Test262.HarnessSelf.verified
#print axioms JsProof.Test262.HarnessSelf.guarded_handler
#print axioms JsProof.Test262.HarnessSelf.no_false_positive
