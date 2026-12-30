import Test262DateClockPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateClockPair.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateClockPair.lexAll s | none
  let c ← DateClockPair.parse ts
  return DateClockPair.check c

theorem advance : checked r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
assert(near(Date(Number.NaN),(new Date()).toString()), "one tick");
assert(near(Date(1,2,3,4,5),(new Date()).toString()), "one tick");
"# = some true := by kernel_rfl
theorem empty : checked r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(),(new Date()).toString()), "one tick");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateClockPair.Ordinary.advance
#print axioms JsProof.Test262.DateClockPair.Ordinary.empty

end JsProof.Test262.DateClockPair.Ordinary
