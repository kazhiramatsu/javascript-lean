import Test262RegExpInvocation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpInvocation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem argument_match : checked r#"var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');"# = some true := by kernel_rfl

theorem argument_replace : checked r#"var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.replace](input,'xyz');assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');"# = some true := by kernel_rfl

theorem argument_single : checked r#"var m=/[ab]/;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');"# = some true := by kernel_rfl

theorem argument_nonempty : checked r#"var m=/[ab]/y;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.replace](input,'xyz');assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpInvocation.Controls

#print axioms JsProof.Test262.RegExpInvocation.Controls.argument_match
#print axioms JsProof.Test262.RegExpInvocation.Controls.argument_replace
#print axioms JsProof.Test262.RegExpInvocation.Controls.argument_single
#print axioms JsProof.Test262.RegExpInvocation.Controls.argument_nonempty
