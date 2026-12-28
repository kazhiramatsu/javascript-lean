import Test262RegExpLegacyCheckpoint
import Test262RegExpModifierSlices

/-! A long file uses the shared byte-exact segment lexer. The parsed
program and complete executable semantics coincide with the small-file
profile. The replay may choose any validated execution checkpoints. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyParts
open RegExpModifierParts (Slice Covered tokens lex join validated)
abbrev parse := RegExpLegacyMatch.parse
abbrev check := RegExpLegacyMatch.check
abbrev lexAll := RegExpLegacyMatch.lexAll

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (lex ss) strict effective ts ∧
    parse ts = some p ∧ RegExpLegacyMatch.Verified p

theorem pass_parts {src header body : String} {ps : List Slice} {program : Program}
    {strict : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (spelling : body = join (ps.map Slice.text)) (covered : Covered 0 ps)
    (parsed : parse (tokens ps) = some program) (ok : check program = true) :
    Pass strict (script strict src) :=
  ⟨ps.map Slice.text,tokens ps,program,lexedWith _ bind comment (validated spelling covered) strict,
    parsed,RegExpLegacyMatch.verified ok⟩

end JsProof.Test262.RegExpLegacyParts
