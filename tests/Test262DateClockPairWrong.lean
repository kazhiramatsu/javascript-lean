import Test262DateClockPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateClockPair.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateClockPair.lexAll s | none
  let c ← DateClockPair.parse ts
  return DateClockPair.check c

theorem negate : checked r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(!near(Date(1),(new Date()).toString()), "one tick");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateClockPair.Wrong.negate

end JsProof.Test262.DateClockPair.Wrong
