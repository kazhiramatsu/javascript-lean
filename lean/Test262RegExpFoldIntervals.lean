import Test262RegExpFoldIntervalsTicket

/-! The script includes precisely the slices used to recover the literals,
input values, group boundaries and expectations of all assertions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFoldIntervals

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (RegExpModifierParts.lex ss) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass (s : Snapshot) {header : String} (comment : headerOK header = true)
    (parsed : parse s.tokens = some s.result.program) :
    ∀ strict, Pass strict (script strict (header ++ s.body)) :=
  fun strict => ⟨_,_,_,lexedWith _ rfl comment
    (RegExpModifierParts.validated rfl s.source.covered) strict,parsed,verified s.result.valid⟩

end JsProof.Test262.RegExpFoldIntervals
