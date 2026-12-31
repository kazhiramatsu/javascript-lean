import Test262DateMidnight
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateMidnight.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateMidnight.lexAll s | return false
  return (DateMidnight.parse ts).isSome

theorem excluded_second_shadow : admitted r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHours(),+0);

let date=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = false := by kernel_rfl
theorem excluded_first_shadow : admitted r#"let Date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHours(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getTime(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = false := by kernel_rfl
theorem excluded_unknown_field : admitted r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHour(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = false := by kernel_rfl
theorem excluded_mutable : admitted r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.setHours(2),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateMidnight.Boundary.excluded_second_shadow
#print axioms JsProof.Test262.DateMidnight.Boundary.excluded_first_shadow
#print axioms JsProof.Test262.DateMidnight.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.DateMidnight.Boundary.excluded_unknown_field
#print axioms JsProof.Test262.DateMidnight.Boundary.excluded_mutable

end JsProof.Test262.DateMidnight.Boundary
