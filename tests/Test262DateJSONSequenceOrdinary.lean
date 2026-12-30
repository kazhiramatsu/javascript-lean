import Test262DateJSONSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONSequence.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONSequence.lexAll s | none
  let c ← DateJSONSequence.parse ts
  return DateJSONSequence.check c

theorem object_identity : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={toISOString:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = some true := by kernel_rfl
theorem getter_order : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var asserted=false;called=false;
assert.sameValue(dateToJSON.call({toISOString:function(){return NaN;},valueOf:function(){called=true;return {};},get toString(){assert.sameValue(called,true);asserted=true;return function(){return 7965921;};}}),NaN);
assert.sameValue(asserted,true);"# = some true := by kernel_rfl
theorem caught_number : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
try{called=false;dateToJSON.call({get toString(){throw 544;},valueOf:function(){called=true;return [];}});}catch(e){assert.sameValue(called,true);assert.sameValue(e,544,'got '+e);}"# = some true := by kernel_rfl
theorem skip_iso : checked r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
called=false;assert.sameValue(dateToJSON.call({get toISOString(){throw new Error("don't read");},valueOf:function(){called=true;return -Infinity;}}),null);assert.sameValue(called,true);assert.throws(TypeError,function(){dateToJSON.call({valueOf:undefined,toString:Math.PI,get toISOString(){throw new Error('unexpected');}});});
assert.throws(TypeError,function(){dateToJSON.call(null);},'guard');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateJSONSequence.Ordinary.object_identity
#print axioms JsProof.Test262.DateJSONSequence.Ordinary.getter_order
#print axioms JsProof.Test262.DateJSONSequence.Ordinary.caught_number
#print axioms JsProof.Test262.DateJSONSequence.Ordinary.skip_iso

end JsProof.Test262.DateJSONSequence.Ordinary
