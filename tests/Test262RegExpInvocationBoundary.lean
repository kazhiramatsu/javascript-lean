import Test262RegExpInvocation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInvocation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,input);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

theorem excluded_arity : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[1],'held');" = false := by kernel_rfl

theorem excluded_newline : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return\nnull;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

theorem excluded_extra : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');void 0;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,arguments;m.exec=function(){self=this;arguments=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],'held');" = false := by kernel_rfl

theorem excluded_repeated : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,self;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

theorem excluded_detach : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=this;n+=1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

theorem excluded_loose : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+ =1;return null;};m[Symbol.match](input);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

theorem excluded_third : accepted "var m=/[ab]/g;var n=0;var input={toString:function(){return 'held';}};var self,xs;m.exec=function(){self=this;xs=arguments;n+=1;return null;};m[Symbol.replace](input,'xyz',1);assert.sameValue(n,1);assert.sameValue(self,m);assert.sameValue(xs.length,1);assert.sameValue(xs[0],'held');" = false := by kernel_rfl

end JsProof.Test262.RegExpInvocation.Boundary

#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_arity
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_detach
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpInvocation.Boundary.excluded_third
