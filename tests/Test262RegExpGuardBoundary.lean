import Test262RegExpGuard
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGuard.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_loose : accepted "var m=/(x)\\1/.exec(\"axx\");if((m==null)||(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_alternative : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)&&(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_different : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)||(n[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_diagnostic : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)||(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[1]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_var : accepted "var RegExp=/(x)\\1/.exec(\"axx\");if((m===null)||(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_throw_line : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)||(m[0]!==\"xx\")){throw\nnew Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_operator : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)| |(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

theorem excluded_trailing : accepted "var m=/(x)\\1/.exec(\"axx\");if((m===null)||(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}effect();" = false := by kernel_rfl

theorem excluded_scope : accepted "var m=/(((a)))\\1\\2\\3/.exec(\"aaaa\");if((m===null)||(m[0]!==\"aaaa\")){throw new Test262Error('capture '+(m&&m[0]));}for(var j=1;j<=3;m++){if((m===null)||(m[j]!==\"a\")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}" = false := by kernel_rfl

theorem excluded_index : accepted "var m=/(((a)))\\1\\2\\3/.exec(\"aaaa\");if((m===null)||(m[0]!==\"aaaa\")){throw new Test262Error('capture '+(m&&m[0]));}for(var j=1;j<=3;j++){if((m===null)||(m[k]!==\"a\")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}" = false := by kernel_rfl

theorem excluded_line : accepted "var m=/(((a)))\\1\\2\\3/.exec(\"aaaa\");if((m===null)||(m[0]!==\"aaaa\")){throw new Test262Error('capture '+(m&&m[0]));}for(var j=1;j<=3;j\r++){if((m===null)||(m[j]!==\"a\")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}" = false := by kernel_rfl

theorem excluded_limit : accepted "var m=/(((a)))\\1\\2\\3/.exec(\"aaaa\");if((m===null)||(m[0]!==\"aaaa\")){throw new Test262Error('capture '+(m&&m[0]));}for(var j=1;j<=1024;j++){if((m===null)||(m[j]!==\"a\")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}" = false := by kernel_rfl

theorem excluded_new : accepted "var m=new RegExp.exec(\"axx\");if((m===null)||(m[0]!==\"xx\")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!==\"x\")){throw new Test262Error('capture '+(m&&m[1]));}" = false := by kernel_rfl

end JsProof.Test262.RegExpGuard.Boundary

#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_alternative
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_diagnostic
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_var
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_throw_line
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_operator
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_limit
#print axioms JsProof.Test262.RegExpGuard.Boundary.excluded_new
