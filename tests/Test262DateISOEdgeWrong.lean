import Test262DateISOEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISOEdge.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateISOEdge.lexAll s | none
  let c ← DateISOEdge.parse ts
  return DateISOEdge.check c

theorem wrong_width : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(maxDateSimple),'10000-01-01T00:00:00.000Z');
"# = some false := by kernel_rfl
theorem wrong_error : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var minDateExtended=utc(-271821,4,20,0,0,0,0);
assert.sameValue(minDateExtended,-8.64e15);
assert.throws(TypeError,()=>iso(minDateExtended-1));
"# = some false := by kernel_rfl
theorem wrong_sign : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var minDateExtended=utc(-271821,4,20,0,0,0,0);
assert.sameValue(minDateExtended,+8.64e15);
assert.throws(RangeError,()=>iso(minDateExtended-1));
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateISOEdge.Wrong.wrong_width
#print axioms JsProof.Test262.DateISOEdge.Wrong.wrong_error
#print axioms JsProof.Test262.DateISOEdge.Wrong.wrong_sign

end JsProof.Test262.DateISOEdge.Wrong
