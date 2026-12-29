import Test262DateClockPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateClockPair.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateClockPair.lexAll s | return false
  return (DateClockPair.parse ts).isSome

theorem excluded_longer : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1001){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_split : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))< =1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"function near(a,b){
 if(a===b){ return
true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_interrupted : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return /*
*/false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(b)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"function Number(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(Number(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_notEmpty : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date(1)).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(self),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"function near(a,a){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function near(a,b){
 if(a===b){ return true; }
 else if(Math.abs(Date.parse(a)-Date.parse(b))<=1000){ return true; }
 else { return false; }
}
assert(near(Date(12,null),(new Date()).toString()), "one tick");
new Date();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_longer
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_split
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_restricted
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_interrupted
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_swapped
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_rebound
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_notEmpty
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_unknown
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_dup
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_missing
#print axioms JsProof.Test262.DateClockPair.Boundary.excluded_extra

end JsProof.Test262.DateClockPair.Boundary
