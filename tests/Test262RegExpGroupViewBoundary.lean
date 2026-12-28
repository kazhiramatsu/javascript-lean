import Test262RegExpGroupView
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupView.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_empty : accepted "" = false := by kernel_rfl

theorem excluded_missing_asserts : accepted "const matcher = /(?<x>a)/; const r = matcher.exec(\"a\");" = false := by kernel_rfl

theorem excluded_missing_call : accepted "const matcher = /(?<x>a)/;" = false := by kernel_rfl

theorem excluded_flag : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/d;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_shadow : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst Object = matcher.exec(\"uw\");\nassert.sameValue(Object.groups.q, \"w\");\nassert.compareArray(Object.keys(Object.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_owner : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = unused.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_result : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(other.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_redeclare : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst matcher = matcher.exec(\"uw\");\nassert.sameValue(matcher.groups.q, \"w\");\nassert.compareArray(Object.keys(matcher.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_double : accepted "const matcher = /(?<q>v)(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_bad_read : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.\"q\", \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_unsupported : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.entries(found.groups), [\"q\",\"r\"]);" = false := by kernel_rfl

theorem excluded_gap : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",,\"r\"]);" = false := by kernel_rfl

theorem excluded_trailing : accepted "const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;\nconst found = matcher.exec(\"uw\");\nassert.sameValue(found.groups.q, \"w\");\nassert.compareArray(Object.keys(found.groups), [\"q\",\"r\"]);unknown();" = false := by kernel_rfl

end JsProof.Test262.RegExpGroupView.Boundary

#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_missing_asserts
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_missing_call
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_owner
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_result
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_redeclare
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_double
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_bad_read
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_gap
#print axioms JsProof.Test262.RegExpGroupView.Boundary.excluded_trailing
