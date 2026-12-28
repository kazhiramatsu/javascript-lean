import Test262RegExpThis
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpThis.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check true ss)
    | none => none
  | .error _ => none

theorem strict_undef : checked r#"var target=null;var cb=function(){target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,undefined);"# = some true := by kernel_rfl

theorem strict_target : checked r#"var target=null;var cb=function(){target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);"# = some false := by kernel_rfl

theorem strict_miss : checked r#"var target=null;var cb=function(){target=this;};/q/[Symbol.replace]('keys',cb);assert.sameValue(target,null);"# = some true := by kernel_rfl

theorem strict_again : checked r#"var target=null;var cb=function(){target=this;};/k/g[Symbol.replace]('kick',cb);assert.sameValue(target,undefined);"# = some true := by kernel_rfl

theorem strict_mistaken : checked r#"var target=null;var cb=function(){target=this;};/x/[Symbol.replace]('keys',cb);assert.sameValue(target,undefined);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpThis.Controls

#print axioms JsProof.Test262.RegExpThis.Controls.strict_undef
#print axioms JsProof.Test262.RegExpThis.Controls.strict_target
#print axioms JsProof.Test262.RegExpThis.Controls.strict_miss
#print axioms JsProof.Test262.RegExpThis.Controls.strict_again
#print axioms JsProof.Test262.RegExpThis.Controls.strict_mistaken
