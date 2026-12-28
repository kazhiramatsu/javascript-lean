import Test262RegExpModifierSlices
import Test262RegExpModifierCheckpoint

/-! Whole Script replay with the original parse, check and Verified.
Only the lexical cuts and evaluation checkpoints are additional inputs.
Every evaluated byte and every post-state is kernel checked. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifierParts

abbrev Program := RegExpModifier.Program
abbrev parse := RegExpModifier.parse
abbrev check := RegExpModifier.check
abbrev lexAll := RegExpModifier.lexAll

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (lex ss) strict effective ts ∧
    RegExpModifier.parse ts = some p ∧ RegExpModifier.Verified p

theorem pass_parts {src header body : String} {ps : List Slice} {program : Program}
    {strict : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (spelling : body = join (ps.map Slice.text)) (covered : Covered 0 ps)
    (parsed : parse (tokens ps) = some program) (ok : check program = true) :
    Pass strict (script strict src) :=
  ⟨ps.map Slice.text,tokens ps,program,lexedWith _ bind comment (validated spelling covered) strict,
    parsed,RegExpModifier.verified ok⟩

end JsProof.Test262.RegExpModifierParts
