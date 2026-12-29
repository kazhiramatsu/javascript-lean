import Test262DateFieldLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldLog.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateFieldLog.lexAll s | return false
  return (DateFieldLog.parse ts).isSome

theorem excluded_line : admitted r#"var trace="";
var left={toString:function(){trace+="a";return
7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var trace="";
var trace={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_redeclare : admitted r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var left={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(other,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_different_log : admitted r#"var trace="";
var left={toString:function(){other+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_literal : admitted r#"var trace="";
var left={toString:function(){trace+=42;return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl
theorem excluded_one_field : admitted r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right); assert.sameValue(trace,"bab");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_line
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_redeclare
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_missing
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_different_log
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_literal
#print axioms JsProof.Test262.DateFieldLog.Boundary.excluded_one_field

end JsProof.Test262.DateFieldLog.Boundary
