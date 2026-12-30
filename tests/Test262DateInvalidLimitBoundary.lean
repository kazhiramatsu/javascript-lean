import Test262DateInvalidLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInvalidLimit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInvalidLimit.lexAll s | return false
  return (DateInvalidLimit.parse ts).isSome

theorem excluded_wrong_index : admitted r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[0]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_increment_line : admitted r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i/*
*/++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"function addToLimit(n){return
864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_wrong_guard : admitted r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<=len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_reorder : admitted r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.valueOf(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_sparse : admitted r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[,Infinity];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl
theorem excluded_adjacent_exponent : admitted r#"function addToLimit(n){return 864e13+n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_wrong_index
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_increment_line
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_return_line
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_wrong_guard
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_reorder
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_sparse
#print axioms JsProof.Test262.DateInvalidLimit.Boundary.excluded_adjacent_exponent

end JsProof.Test262.DateInvalidLimit.Boundary
