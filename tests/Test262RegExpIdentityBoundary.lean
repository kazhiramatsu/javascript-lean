import Test262RegExpIdentity
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpIdentity.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unknown : accepted "var a=/k/i;var b=RegExp(a,flags);a.probe=5;assert.sameValue(b.probe,5);" = false := by kernel_rfl

theorem excluded_declaration : accepted "var a=/k/i;var b=RegExp(a,flags);a.probe=5;assert.sameValue(b.probe,5);var other;" = false := by kernel_rfl

theorem excluded_initialized : accepted "var a=/k/i;var b=RegExp(a,flags);a.probe=5;assert.sameValue(b.probe,5);var flags=undefined;" = false := by kernel_rfl

theorem excluded_alias : accepted "var a=/k/i;var b=RegExp(a,a);a.probe=5;assert.sameValue(b.probe,5);" = false := by kernel_rfl

theorem excluded_different : accepted "var a=/k/i;var b=RegExp(a);a.probe=5;assert.sameValue(a.probe,5);" = false := by kernel_rfl

theorem excluded_property : accepted "var a=/k/i;var b=RegExp(a);a.probe=5;assert.sameValue(b.another,5);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp=/k/i;var b=RegExp(a);a.probe=5;assert.sameValue(b.probe,5);" = false := by kernel_rfl

theorem excluded_misread : accepted "var a=/x/gmi;var b=new RegExp(a);assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.multiline);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);" = false := by kernel_rfl

theorem excluded_override : accepted "var a=/x/gmi;var b=new RegExp(a,\"\");assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.global);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);" = false := by kernel_rfl

theorem excluded_nonempty : accepted "var a=/x/gmi;var b=new RegExp(a,(function(){return undefined;})());assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.global);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);" = false := by kernel_rfl

theorem excluded_unknown_fn : accepted "var a=/x/gmi;var b=new RegExp(a,missing());assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.global);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);" = false := by kernel_rfl

theorem excluded_unseen : accepted "var a=/x/gmi;var b=new RegExp(a);assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.global);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);later();" = false := by kernel_rfl

end JsProof.Test262.RegExpIdentity.Boundary

#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_declaration
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_initialized
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_misread
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_override
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_nonempty
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_unknown_fn
#print axioms JsProof.Test262.RegExpIdentity.Boundary.excluded_unseen
