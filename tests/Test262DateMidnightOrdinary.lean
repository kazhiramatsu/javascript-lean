import Test262DateMidnight
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateMidnight.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateMidnight.lexAll s | none
  let c ← DateMidnight.parse ts
  return DateMidnight.check c

theorem before_after : checked r#"let date=new Date(1969,11,31);
assert.sameValue(date.getTime()<0,true);
assert.sameValue(date.getHours(),+0);

let utc=new Date(Date.UTC(2000,1,29));
assert.sameValue(utc.getTime()<0,false);
assert.sameValue(utc.getUTCMilliseconds(),+0);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateMidnight.Ordinary.before_after

end JsProof.Test262.DateMidnight.Ordinary
