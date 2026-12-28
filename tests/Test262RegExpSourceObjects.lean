import Test262RegExpSource
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSource.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem objects_proto : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.sameValue(get.call(RegExp.prototype),"(?:)");"# = some true := by kernel_rfl

theorem objects_plain : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call({});});assert.throws(TypeError,function(){get.call([]);});"# = some true := by kernel_rfl

theorem objects_arguments : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call(arguments);});"# = some true := by kernel_rfl

theorem objects_callable : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call(()=>{});});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSource.Controls

#print axioms JsProof.Test262.RegExpSource.Controls.objects_proto
#print axioms JsProof.Test262.RegExpSource.Controls.objects_plain
#print axioms JsProof.Test262.RegExpSource.Controls.objects_arguments
#print axioms JsProof.Test262.RegExpSource.Controls.objects_callable
