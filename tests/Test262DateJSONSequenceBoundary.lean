import Test262DateJSONSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONSequence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateJSONSequence.lexAll s | return false
  return (DateJSONSequence.parse ts).isSome

theorem excluded_computed : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={['toISOString']:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_this_value : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={toISOString:function(a){called=true;assert.sameValue(this,obj);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_noarg : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={toISOString:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,1);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={toISOString:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return/*
*/obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_separated : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
try{called=false;dateToJSON.call({get toString(){throw
544;},valueOf:function(){called=true;return [];}});}catch(e){assert.sameValue(called,true);assert.sameValue(e,544,'got '+e);}"# = false := by kernel_rfl
theorem excluded_mutator : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var asserted=false;called=false;
assert.sameValue(dateToJSON.call({toISOString:function(){return NaN;},valueOf:function(){called=true;return {};},get toString(){assert.sameValue(called,true);called=false;return function(){return 7965921;};}}),NaN);
assert.sameValue(asserted,true);"# = false := by kernel_rfl
theorem excluded_constructor : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date(1);invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
called=false;assert.sameValue(dateToJSON.call({get toISOString(){throw new Error("don't read");},valueOf:function(){called=true;return -Infinity;}}),null);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_ref : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.propertyIsEnumerable('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
called=false;assert.sameValue(dateToJSON.call({get toISOString(){throw new Error("don't read");},valueOf:function(){called=true;return -Infinity;}}),null);assert.sameValue(called,true);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var called;var dateToJSON=Date.prototype.toJSON;
assert.sameValue(Date.prototype.hasOwnProperty('toJSON'),true);
assert.sameValue(typeof dateToJSON,'function');
var invalidDate=new Date();invalidDate.setTime(NaN);
assert.sameValue(JSON.stringify({p:invalidDate}),'{"p":null}');
assert.sameValue(dateToJSON.length,1);
var o={toISOString:function(a){called=true;assert.sameValue(this,o);assert.sameValue(a,undefined);assert.sameValue(arguments.length,0);return obj;}};
var obj={};called=false;assert.sameValue(dateToJSON.call(o),obj);assert.sameValue(called,true);obj.p=12;"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_computed
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_this_value
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_noarg
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_spaced
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_separated
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_mutator
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_constructor
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_ref
#print axioms JsProof.Test262.DateJSONSequence.Boundary.excluded_extra

end JsProof.Test262.DateJSONSequence.Boundary
