import Test262RegExpNamed
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNamed.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem exec_poison : checked r#"var m=/z/g;var item={get 0(){throw new Test262Error();}};m.exec=function(){return item;};assert.throws(Test262Error,function(){m[Symbol.match]('x');});"# = some true := by kernel_rfl

theorem exec_identity : checked r#"var m=/x/;var self;var n=0;m.exec=function(){self=this;n++;return null;};assert.sameValue(m[Symbol.match]('x'),null);assert.sameValue(self,m);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem exec_absent : checked r#"var m={};assert.throws(TypeError,function(){RegExp.prototype[Symbol.match].call(m);});"# = some true := by kernel_rfl

theorem exec_custom : checked r#"var m={flags:'g',exec(){return null;}};assert.sameValue(RegExp.prototype[Symbol.match].call(m),null);assert.sameValue(m.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNamed.Controls

#print axioms JsProof.Test262.RegExpNamed.Controls.exec_poison
#print axioms JsProof.Test262.RegExpNamed.Controls.exec_identity
#print axioms JsProof.Test262.RegExpNamed.Controls.exec_absent
#print axioms JsProof.Test262.RegExpNamed.Controls.exec_custom
