import Test262RegExpUnitSamples
import Test262Reflexivity

/-! Segment hints cannot insert missing line terminators, hide a suffix,
or move a successful statement to the error tail. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
set_option maxRecDepth 29000
namespace JsProof.Test262.RegExpTemplateSegments.Boundary

private def readSegments (ss : List String) (s : String) : Bool := Id.run do
  let .ok ts := lex ss s | return false
  return (RegExpUnitEscape.parse ts).isSome

private def acceptable (ss : List String) := readSegments ss (RegExpNameParts.join ss)

private def a := r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}"), ["\u{1D11E}"]);"#
private def b := r#"assert.throws(SyntaxError, () => eval(`/[\\u]/u`));"#
private def c := "// another statement cannot start in this comment"

example : acceptable [a,"\n" ++ c,"\r\n" ++ b] = true := by kernel_rfl
example : acceptable [a ++ " // trailing","\n/* gap */ " ++ b,"\n"] = true := by kernel_rfl
example : readSegments [a,"\n" ++ b] (a ++ b) = false := by kernel_rfl
example : readSegments [a,"\n" ++ b] (a ++ "\n" ++ c ++ "\n" ++ b) = false := by kernel_rfl
example : acceptable [a ++ " " ++ c,b] = false := by kernel_rfl
example : acceptable [a,"\n/* open","\n*/ " ++ b] = false := by kernel_rfl
example : acceptable [a,"\nassert.throws(SyntaxError, ()","\n=> eval(`/[\\\\u]/u`));"] = false :=
  by kernel_rfl
example : acceptable [a,"\n" ++ b,"\n" ++ a] = false := by kernel_rfl
example : acceptable [c ++ a,"\n" ++ b] = false := by kernel_rfl
example : acceptable [a,"\n" ++ b,"\nunaccounted();"] = false := by kernel_rfl
example : ¬ Seen true 0 ⟨"",1,0,[]⟩ := fun h => Nat.noConfusion h.pos
example : ¬ Seen false 3 ⟨"",3,1,[]⟩ := fun h => Nat.noConfusion h.size

end JsProof.Test262.RegExpTemplateSegments.Boundary
#print axioms JsProof.Test262.RegExpTemplateSegments.append_permitted
#print axioms JsProof.Test262.RegExpTemplateSegments.append_kinds
#print axioms JsProof.Test262.RegExpTemplateSegments.scanned
#print axioms JsProof.Test262.RegExpTemplateSegments.tokens
