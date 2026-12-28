import Test262RegExpQuote
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpQuote.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_suffix : accepted "var rx=eval(\"/\"+/a+/.source+\"/i\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_missing : accepted "var rx=eval(\"/\"+/a+/.source+\"\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_leading : accepted "var rx=eval(\";\"+/a+/.source+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_flags : accepted "var rx=eval(\"/\"+/a+/g.source+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_unicode : accepted "var rx=eval(\"/\"+/a+/u.source+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var rx=eval(\"/\"+/a+/.source+\"/\");\nassert.sameValue(z.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_mutation : accepted "var rx=eval(\"/\"+/a+/.source+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");\nrx.exec = null;" = false := by kernel_rfl

theorem excluded_global : accepted "var eval=eval(\"/\"+/a+/.source+\"/\");\nassert.sameValue(eval.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_argument : accepted "var rx=(0,eval)(\"/\"+/a+/.source+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_unsupported : accepted "var rx=eval(\"/\"+/a+/.flags+\"/\");\nassert.sameValue(rx.test(\"aaa\"),true,\"outcome\");" = false := by kernel_rfl

theorem excluded_empty : accepted "var rx=eval(\"/\"+/a+/.source+\"/\");" = false := by kernel_rfl

end JsProof.Test262.RegExpQuote.Boundary

#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_leading
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_mutation
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpQuote.Boundary.excluded_empty
