import Test262RegExpMatchReject
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchReject.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem reject_receiver : checked r#"var current;var apply=function(){RegExp.prototype[Symbol.matchAll].call(current,'s');};current=undefined;assert.throws(TypeError,apply,'check');current=1;assert.throws(TypeError,apply,'check');current=Symbol();assert.throws(TypeError,apply,'check');"# = some true := by kernel_rfl

theorem reject_ctor : checked r#"var r=/./;function apply(){r[Symbol.matchAll]('s');}r.constructor=false;assert.throws(TypeError,apply,'check');r.constructor='a';assert.throws(TypeError,apply,'check');r.constructor=null;assert.throws(TypeError,apply,'check');"# = some true := by kernel_rfl

theorem reject_species : checked r#"var r=/./;var o={};r.constructor=o;var apply=function(){r[Symbol.matchAll]('s');}
o[Symbol.species]=-1;assert.throws(TypeError,apply,'check');o[Symbol.species]=Symbol();assert.throws(TypeError,apply,'check');o[Symbol.species]=true;assert.throws(TypeError,apply,'check');o[Symbol.species]='';assert.throws(TypeError,apply,'check');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatchReject.Controls

#print axioms JsProof.Test262.RegExpMatchReject.Controls.reject_receiver
#print axioms JsProof.Test262.RegExpMatchReject.Controls.reject_ctor
#print axioms JsProof.Test262.RegExpMatchReject.Controls.reject_species
