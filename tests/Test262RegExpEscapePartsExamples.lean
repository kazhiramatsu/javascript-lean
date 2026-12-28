import Test262RegExpEscapeParts
import Test262Reflexivity

/-! A checkpoint is a proposal. Earlier bindings cannot be discarded.
Including a second declaration in a later slice still fails parsing. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts.Examples
open RegExpModifierParts (Slice scanAt tokens)

private def piece (text : String) (offset : Nat) : Slice :=
  ⟨text,offset,text.utf8ByteSize,(scanAt offset text.utf8ByteSize text).getD []⟩

private def first : Block :=
  ⟨piece "const x='b';" 0,[.bind "x" (.literal [98])],[("x",[98])]⟩

private def second : Block :=
  ⟨piece "\nassert.sameValue(RegExp.escape(x),'\\\\x62');" 12,
    [.same (.ref "x") (.literal [92,120,54,50])],[]⟩

theorem linked : Chain 0 [] [first,second] := by
  refine .next (by kernel_rfl) ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩ ?_
  exact .next (by kernel_rfl) ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩ .empty

theorem whole : parse (tokens [first.source,second.source]) = some (program [first,second]) :=
  by kernel_rfl

theorem reset : RegExpEscape.run [] second.body = none := by kernel_rfl

theorem forge : ¬({first with added := [("x",[97])]} : Block).Valid [] := by
  intro h
  have wrong := h.2
  cases wrong

theorem shadow :
    parse (tokens [first.source,piece "\nconst x='c';" 12,second.source]) = none := by kernel_rfl

end JsProof.Test262.RegExpEscapeParts.Examples
#print axioms JsProof.Test262.RegExpEscapeParts.Examples.linked
#print axioms JsProof.Test262.RegExpEscapeParts.Examples.whole
#print axioms JsProof.Test262.RegExpEscapeParts.Examples.reset
#print axioms JsProof.Test262.RegExpEscapeParts.Examples.forge
#print axioms JsProof.Test262.RegExpEscapeParts.Examples.shadow
