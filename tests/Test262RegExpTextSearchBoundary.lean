import Test262RegExpTextSearch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTextSearch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_swap : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(subject, rx); }\nassert.sameValue(locate(/a/u), 2);" = false := by kernel_rfl

theorem excluded_shadow : accepted "const Symbol = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/u), 2);" = false := by kernel_rfl

theorem excluded_broken_return : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return\nRegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/u), 2);" = false := by kernel_rfl

theorem excluded_split_comment : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return/*\r\n*/RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/u), 2);" = false := by kernel_rfl

theorem excluded_formal : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(r, subject); }\nassert.sameValue(locate(/a/u), 2);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/uu), 2);" = false := by kernel_rfl

theorem excluded_two_modes : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/uv), 2);" = false := by kernel_rfl

theorem excluded_loose_escape : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/\\p{sc=han}/v), 2);" = false := by kernel_rfl

theorem excluded_unguarded : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/\\p{sc=Han}/), 2);" = false := by kernel_rfl

theorem excluded_extra : accepted "const subject = '𠀀a👩‍👧';\nfunction locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }\nassert.sameValue(locate(/a/u), 2); unexpected;" = false := by kernel_rfl

end JsProof.Test262.RegExpTextSearch.Boundary

#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_swap
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_broken_return
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_split_comment
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_two_modes
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_loose_escape
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_unguarded
#print axioms JsProof.Test262.RegExpTextSearch.Boundary.excluded_extra
