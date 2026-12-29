import Test262DateFieldLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldLog.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFieldLog.lexAll s | none
  let c ← DateFieldLog.parse ts
  return DateFieldLog.check c

theorem reverse : checked r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
new Date(right,left,right); assert.sameValue(trace,"abb");
"# = some false := by kernel_rfl
theorem alias_omitted : checked r#"var trace="";
var left={toString:function(){trace+="a";return 7;}};
var right={toString:function(){trace+="b";return 3;}};
Date.UTC(left,left,right,left,right,right,left); assert.sameValue(trace,"ababba");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldLog.Wrong.reverse
#print axioms JsProof.Test262.DateFieldLog.Wrong.alias_omitted

end JsProof.Test262.DateFieldLog.Wrong
