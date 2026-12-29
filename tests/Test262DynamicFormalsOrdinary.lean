import Test262DynamicFormals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFormals.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicFormals.lexAll s | none
  let c ← DynamicFormals.parse ts
  return DynamicFormals.check c

theorem mixed_duplicate : checked r#"assert.throws(SyntaxError,function(){new Function("left,right","left","'use strict';return 0;");});"# = some true := by kernel_rfl
theorem unrestricted : checked r#"var made=Function("eval","arg","arg","return arg;");"# = some true := by kernel_rfl
theorem forbid_arguments : checked r#"assert.throws(SyntaxError,function(){Function("arguments","'use strict';");});"# = some true := by kernel_rfl
theorem forbid_eval : checked r#"assert.throws(SyntaxError,function(){Function("eval","'use strict';return;");});"# = some true := by kernel_rfl
theorem strict_with : checked r#"assert.throws(SyntaxError,function(){Function("x","'use strict';with({}){}");});"# = some true := by kernel_rfl
theorem caller_only : checked r#"Function("y,y","return;");"# = some true := by kernel_rfl
theorem strict_unique : checked r#"new Function("z","'use strict';return z;");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicFormals.Ordinary.mixed_duplicate
#print axioms JsProof.Test262.DynamicFormals.Ordinary.unrestricted
#print axioms JsProof.Test262.DynamicFormals.Ordinary.forbid_arguments
#print axioms JsProof.Test262.DynamicFormals.Ordinary.forbid_eval
#print axioms JsProof.Test262.DynamicFormals.Ordinary.strict_with
#print axioms JsProof.Test262.DynamicFormals.Ordinary.caller_only
#print axioms JsProof.Test262.DynamicFormals.Ordinary.strict_unique

end JsProof.Test262.DynamicFormals.Ordinary
