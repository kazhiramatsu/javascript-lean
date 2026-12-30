import Test262DateInvalidLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInvalidLimit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInvalidLimit.lexAll s | none
  let c ← DateInvalidLimit.parse ts
  return DateInvalidLimit.check c

theorem wrong_tie : checked r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),false);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = some false := by kernel_rfl
theorem finite : checked r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[addToLimit(0.5)];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),NaN);
}
"# = some false := by kernel_rfl
theorem wrong_slot : checked r#"function addToLimit(n){return 864e13 + n;}
assert.sameValue(8640000000000000===addToLimit(0.5),true);
var times=[Number.MAX_VALUE];
for(var i=0,len=times.length;i<len;i++){
var d=new Date();
assert.sameValue(d.setTime(times[i]),NaN);
assert.sameValue(d.getTime(),NaN);
assert.sameValue(d.valueOf(),-0);
}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInvalidLimit.Wrong.wrong_tie
#print axioms JsProof.Test262.DateInvalidLimit.Wrong.finite
#print axioms JsProof.Test262.DateInvalidLimit.Wrong.wrong_slot

end JsProof.Test262.DateInvalidLimit.Wrong
