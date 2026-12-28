import Test262RegExpSplitForeign
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitForeign.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem realm_empty : checked r#"var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);"# = some true := by kernel_rfl

theorem realm_number : checked r#"var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=42;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);"# = some true := by kernel_rfl

theorem realm_unset : checked r#"var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /n/;');Tool.prototype=undefined;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);"# = some true := by kernel_rfl

theorem realm_local : checked r#"var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=Object.prototype;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),Object.prototype);"# = some true := by kernel_rfl

theorem realm_cross : checked r#"var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=sandbox.Object.prototype;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitForeign.Controls

#print axioms JsProof.Test262.RegExpSplitForeign.Controls.realm_empty
#print axioms JsProof.Test262.RegExpSplitForeign.Controls.realm_number
#print axioms JsProof.Test262.RegExpSplitForeign.Controls.realm_unset
#print axioms JsProof.Test262.RegExpSplitForeign.Controls.realm_local
#print axioms JsProof.Test262.RegExpSplitForeign.Controls.realm_cross
