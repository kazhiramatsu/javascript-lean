import Test262DateMidnight
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateMidnight.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateMidnight.lexAll s | none
  let c ← DateMidnight.parse ts
  return DateMidnight.check c

theorem wrong_sign : checked r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHours(),-0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = some false := by kernel_rfl
theorem wrong_utc : checked r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHours(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),-0);
"# = some false := by kernel_rfl
theorem wrong_epoch : checked r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,false);
assert.sameValue(date.getHours(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateMidnight.Wrong.wrong_sign
#print axioms JsProof.Test262.DateMidnight.Wrong.wrong_utc
#print axioms JsProof.Test262.DateMidnight.Wrong.wrong_epoch

end JsProof.Test262.DateMidnight.Wrong
