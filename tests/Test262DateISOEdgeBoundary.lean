import Test262DateISOEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISOEdge.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateISOEdge.lexAll s | return false
  return (DateISOEdge.parse ts).isSome

theorem excluded_early_return : admitted r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return
date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(maxDateSimple),'+010000-01-01T00:00:00.000Z');
"# = false := by kernel_rfl
theorem excluded_offset : admitted r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month+1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(maxDateSimple),'+010000-01-01T00:00:00.000Z');
"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"function iso(t){return new Date(0).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(maxDateSimple),'+010000-01-01T00:00:00.000Z');
"# = false := by kernel_rfl
theorem excluded_different_binding : admitted r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(minDateSimple),'+010000-01-01T00:00:00.000Z');
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var Date=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(Date),'+010000-01-01T00:00:00.000Z');
"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateExtended=utc(+275760,9,13,0,0,0,0);
assert.sameValue(maxDateExtended,+8.64e15);
assert.throws(RangeError,()
=>iso(maxDateExtended+1));
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_early_return
#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_offset
#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_different_binding
#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateISOEdge.Boundary.excluded_arrow

end JsProof.Test262.DateISOEdge.Boundary
