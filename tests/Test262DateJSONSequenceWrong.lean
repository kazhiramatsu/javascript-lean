import Test262DateJSONSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONSequence.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONSequence.lexAll s | none
  let c ← DateJSONSequence.parse ts
  return DateJSONSequence.check c

theorem wrong_arity : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,0);
var o={toISOString:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = some false := by kernel_rfl
theorem wrong_throw : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
try{called=false;dateToJSON.call({get toString(){throw 544;},valueOf:function(){called=true;return [];}});}catch(e){assert.sameValue(called,true);assert.sameValue(e,543,'got '+e);}"# = some false := by kernel_rfl
theorem getter_skipped : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var asserted=false;called=false;
assert.sameValue(dateToJSON.call({toISOString:function(){return NaN;},valueOf:function(){called=true;return {};},get toString(){assert.sameValue(called,true);asserted=true;return function(){return 7965921;};}}),NaN);
assert.sameValue(asserted,false);"# = some false := by kernel_rfl
theorem nonfinite : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
called=false;assert.sameValue(dateToJSON.call({get toISOString(){throw new Error("don't read");},valueOf:function(){called=true;return -Infinity;}}),false);assert.sameValue(called,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONSequence.Wrong.wrong_arity
#print axioms JsProof.Test262.DateJSONSequence.Wrong.wrong_throw
#print axioms JsProof.Test262.DateJSONSequence.Wrong.getter_skipped
#print axioms JsProof.Test262.DateJSONSequence.Wrong.nonfinite

end JsProof.Test262.DateJSONSequence.Wrong
