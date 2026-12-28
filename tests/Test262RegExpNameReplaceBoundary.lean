import Test262RegExpNameReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_duplicate : accepted "assert.sameValue(/(?<k>p)(?<k>q)/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_alias : accepted "assert.sameValue(/(?<k>p)(?<\\u006B>q)/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_invalid : accepted "assert.sameValue(/(?<🫐>q)/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_empty : accepted "assert.sameValue(/(?<>q)/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.sameValue(/(?<k>q)/gug[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_quantifier : accepted "assert.sameValue(/(?<k>q)+/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_method : accepted "assert.sameValue(/(?<k>q)/[Symbol.match](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_fake : accepted "assert.sameValue(/(?<k>q)/[\"Symbol.replace\"](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_wrong : accepted "assert.sameValue(/(?<k>q)/[Other.replace](\"pqr\", \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_arg : accepted "assert.sameValue(/(?<k>q)/[Symbol.replace](obj, \"$<missing>$1\"), \"pqr\");" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert.sameValue(/(?<k>q)/[Symbol.replace](\"pqr\", \"$<missing>$1\"), \"pqr\"); poison();" = false := by kernel_rfl

end JsProof.Test262.RegExpNameReplace.Boundary

#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_quantifier
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_fake
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_arg
#print axioms JsProof.Test262.RegExpNameReplace.Boundary.excluded_suffix
