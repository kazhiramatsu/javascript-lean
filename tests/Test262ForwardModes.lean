import Test262Forward
import Test262Reflexivity

/-! Both Script modes must be certified. A single passing observation
gives no guarantee for the other invocation's parameter map. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForwardScripts.Controls

private def verdicts (source : String) : Option (Bool × Bool × Bool) := do
  let .ok ts := lexAll source | none
  let ss ← parse ts
  return (inMode false ss,inMode true ss,check ss)

theorem formal_write_sloppy : verdicts r#"var probe=function(entry){entry=14;return Array.prototype.indexOf.call(arguments,14);};assert.sameValue(probe(2),0);"# = some (true,false,false) := by kernel_rfl

theorem formal_write_strict : verdicts r#"var probe=function(entry){entry=14;return Array.prototype.indexOf.call(arguments,14);};assert.sameValue(probe(2),-1);"# = some (false,true,false) := by kernel_rfl

theorem entry_write_sloppy : verdicts r#"var probe=function(entry){arguments[0]=7;return Array.prototype.indexOf.call(arguments,entry);};assert.sameValue(probe(3),0);"# = some (true,false,false) := by kernel_rfl

theorem entry_write_strict : verdicts r#"var probe=function(entry){arguments[0]=7;return Array.prototype.indexOf.call(arguments,entry);};assert.sameValue(probe(3),-1);"# = some (false,true,false) := by kernel_rfl

theorem map_alias_sloppy : verdicts r#"function callbackfn(value){return value;}var wrap=function(entry){entry=21;return Array.prototype.map.call(arguments,callbackfn);};var observed=wrap(4);assert.sameValue(observed[0],21);"# = some (true,false,false) := by kernel_rfl

theorem map_alias_strict : verdicts r#"function callbackfn(value){return value;}var wrap=function(entry){entry=21;return Array.prototype.map.call(arguments,callbackfn);};var observed=wrap(4);assert.sameValue(observed[0],4);"# = some (false,true,false) := by kernel_rfl

theorem formal_projection_sloppy : verdicts r#"var probe=function(entry,needle){entry=needle;return Array.prototype.lastIndexOf.call(arguments,4);};assert.sameValue(probe(4,8),-1);"# = some (true,false,false) := by kernel_rfl

theorem formal_projection_strict : verdicts r#"var probe=function(entry,needle){entry=needle;return Array.prototype.lastIndexOf.call(arguments,4);};assert.sameValue(probe(4,8),0);"# = some (false,true,false) := by kernel_rfl

theorem captured_change_sloppy : verdicts r#"var captured;var probe=function(entry){entry=31;captured=arguments;return Array.prototype.indexOf.call(arguments,entry);};probe(2);assert.sameValue(captured[0],31);"# = some (true,false,false) := by kernel_rfl

theorem captured_change_strict : verdicts r#"var captured;var probe=function(entry){entry=31;captured=arguments;return Array.prototype.indexOf.call(arguments,entry);};probe(2);assert.sameValue(captured[0],2);"# = some (false,true,false) := by kernel_rfl

end JsProof.Test262.ForwardScripts.Controls

#print axioms JsProof.Test262.ForwardScripts.Controls.formal_write_sloppy
#print axioms JsProof.Test262.ForwardScripts.Controls.formal_write_strict
#print axioms JsProof.Test262.ForwardScripts.Controls.entry_write_sloppy
#print axioms JsProof.Test262.ForwardScripts.Controls.entry_write_strict
#print axioms JsProof.Test262.ForwardScripts.Controls.map_alias_sloppy
#print axioms JsProof.Test262.ForwardScripts.Controls.map_alias_strict
#print axioms JsProof.Test262.ForwardScripts.Controls.formal_projection_sloppy
#print axioms JsProof.Test262.ForwardScripts.Controls.formal_projection_strict
#print axioms JsProof.Test262.ForwardScripts.Controls.captured_change_sloppy
#print axioms JsProof.Test262.ForwardScripts.Controls.captured_change_strict
