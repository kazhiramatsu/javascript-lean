import Test262RegExpQuoteUnicode
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpQuoteUnicode.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_mismatch : accepted "var rx;\nrx = eval(\"/\" + /\\uD83D\\uDC08/u.source + \"/\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_flag : accepted "var rx;\nrx = eval(\"/\" + /\\uD83D\\uDC08/v.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_legacy : accepted "var rx;\nrx = eval(\"/\" + /\\uD83D\\uDC08/.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_quoted : accepted "var rx;\nrx = eval(\"/\" + /\\u{d83d}\\u{dc08}/u.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_unclosed : accepted "var rx;\nrx = eval(\"/\" + /\\u{1F408/u.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_overflow : accepted "var rx;\nrx = eval(\"/\" + /\\u{110000}/u.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_target : accepted "var rx;\nother = eval(\"/\" + /\\uD83D\\uDC08/u.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_extra : accepted "var rx;\nrx = eval(\"/\" + /\\uD83D\\uDC08/u.source + \"/u\");\nassert.sameValue(rx.test(\"🐈\"),true);\nfx();" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp;\nRegExp = eval(\"/\" + /\\uD83D\\uDC08/u.source + \"/u\");\nassert.sameValue(RegExp.test(\"🐈\"),true);" = false := by kernel_rfl

theorem excluded_empty : accepted "var rx;\nrx = eval(\"/\" + /\\uD83D\\uDC08/u.source + \"/u\");\n" = false := by kernel_rfl

end JsProof.Test262.RegExpQuoteUnicode.Boundary

#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_quoted
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_unclosed
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_overflow
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpQuoteUnicode.Boundary.excluded_empty
