import Test262OptionalLoopRead

/-!
Whole-Script correspondence for the ordinary loop clients of
optional chaining. The report includes the access order and both
user-visible counters at the final loop boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
def Pass (strict : Bool) (source : String) :=
  ∃ ts p out, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧
    evaluate p = some out ∧ accept p out = true

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : Optional.lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨out,run,yes⟩ := (check_iff p).mp ok
  exact ⟨ts,p,out,lexedWith Optional.lex bind comment tokens strict,parsed,run,yes⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧
      evaluate p = some (observed p) ∧ Agrees p := by
  obtain ⟨ts,p,out,lexed,parsed,run,yes⟩ := ok
  exact ⟨ts,p,lexed,parsed,execution p,(answer p).mp ((check_iff p).mpr ⟨out,run,yes⟩)⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,_,yes⟩ := checked ok
  exact ⟨ts,p,lexed,parsed,(answer p).mpr yes⟩

end JsProof.Test262.OptionalLoop
