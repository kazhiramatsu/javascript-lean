import Test262RegExpEscapeBlocks

/-! Lexing in small pieces leaves one complete parse. Each piece has
a separate exact execution equation. The conclusion is the stage 261
whole-program semantics, including every declaration and observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts
open RegExpModifierParts (Slice lex join tokens validated)

abbrev Program := RegExpEscape.Program
abbrev parse := RegExpEscape.parse
abbrev check := RegExpEscape.check
abbrev lexAll := RegExpEscape.lexAll

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (lex ss) strict effective ts ∧
    RegExpEscape.parse ts = some p ∧ RegExpEscape.Verified p

theorem pass_parts {src header body : String} {bs : List Block} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (spelling : body = join ((bs.map Block.source).map Slice.text)) (chain : Chain 0 [] bs)
    (parsed : parse (tokens (bs.map Block.source)) = some (program bs)) :
    Pass strict (script strict src) :=
  ⟨_,_,_,lexedWith _ bind comment (validated spelling chain.covered) strict,parsed,
    RegExpEscape.verified (same_program chain)⟩

end JsProof.Test262.RegExpEscapeParts
