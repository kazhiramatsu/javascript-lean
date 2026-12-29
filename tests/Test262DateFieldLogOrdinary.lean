import Test262DateFieldLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldLog.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFieldLog.lexAll s | none
  let c ← DateFieldLog.parse ts
  return DateFieldLog.check c

theorem repeated_receiver : checked r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = some true := by kernel_rfl
theorem all_positions : checked r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
Date.UTC(left,left,right,left,right,right,left); assert.sameValue(trace,"aababba");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateFieldLog.Ordinary.repeated_receiver
#print axioms JsProof.Test262.DateFieldLog.Ordinary.all_positions

end JsProof.Test262.DateFieldLog.Ordinary
