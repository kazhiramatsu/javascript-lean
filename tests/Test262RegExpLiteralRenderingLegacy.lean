import Test262RegExpLiteralRendering
import Test262Reflexivity

/-! Terminal escapes use the capture-free Annex B fragment. A flag,
a capture, a following digit or a word boundary leaves that fragment.
The wrong second comparison catches accidental single-row parsing. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiteralRendering.Legacy
open Objects.RegExpRenderingChoice

private def seen (source : String) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some ss := parse ts | return false
  return check ss

theorem literal_two :
    seen r#"assert.sameValue(/\6/.source,"\\6");assert.sameValue(/\z/.source,"\\z");"# =
      true := by kernel_rfl
theorem prefix_two :
    seen r#"assert.sameValue(/b\2/.source,"b\\2");assert.sameValue(/g\e/.source,"g\\e");"# =
      true := by kernel_rfl
theorem wrong_second :
    seen r#"assert.sameValue(/m\7/.source,"m\\7");assert.sameValue(/x\z/.source,"z");"# =
      false := by kernel_rfl
theorem boundary :
    seen r#"assert.sameValue(/\b/.source,"\\b");"# = false := by kernel_rfl
theorem extended :
    seen r#"assert.sameValue(/\23/.source,"\\23");"# = false := by kernel_rfl
theorem reference :
    seen r#"assert.sameValue(/(g)\1/.source,"(g)\\1");"# = false := by kernel_rfl
theorem nonterminal :
    seen r#"assert.sameValue(/\1x/.source,"\\1x");"# = false := by kernel_rfl
theorem flagged :
    seen r#"assert.sameValue(/\a/i.source,"\\a");"# = false := by kernel_rfl
theorem octal : body [92,49,47] = some [1] := rfl
theorem identity : body [92,97,47] = some [97] := rfl

#print axioms JsProof.Objects.RegExpRenderingChoice.terminal_octal
#print axioms JsProof.Objects.RegExpRenderingChoice.roundtrip
#print axioms JsProof.Test262.RegExpLiteralRendering.pass_cut
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.literal_two
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.prefix_two
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.wrong_second
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.boundary
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.extended
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.reference
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.nonterminal
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.flagged
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.octal
#print axioms JsProof.Test262.RegExpLiteralRendering.Legacy.identity

end JsProof.Test262.RegExpLiteralRendering.Legacy
