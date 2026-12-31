import Test262DateISOEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISOEdge.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateISOEdge.lexAll s | none
  let c ← DateISOEdge.parse ts
  return DateISOEdge.check c

theorem six_digit_year : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateSimple=utc(10000,1,1,0,0,0,0);
assert.sameValue(iso(maxDateSimple),'+010000-01-01T00:00:00.000Z');
"# = some true := by kernel_rfl
theorem negative_year : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var minDateSimple=utc(0,1,1,0,0,0,0);
assert.sameValue(iso(minDateSimple-1),'-000001-12-31T23:59:59.999Z');
"# = some true := by kernel_rfl
theorem outside : checked r#"function iso(t){return new Date(t).toISOString();}
function utc(year,month,day,hour,minute,second,millis){
  var date=new Date(0);
  date.setUTCFullYear(year,month-1,day);
  date.setUTCHours(hour,minute,second,millis);
  return date.getTime();
}
var maxDateExtended=utc(+275760,9,13,0,0,0,0);
assert.sameValue(maxDateExtended,+8.64e15);
assert.throws(RangeError,()=>iso(maxDateExtended+1));
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateISOEdge.Ordinary.six_digit_year
#print axioms JsProof.Test262.DateISOEdge.Ordinary.negative_year
#print axioms JsProof.Test262.DateISOEdge.Ordinary.outside

end JsProof.Test262.DateISOEdge.Ordinary
