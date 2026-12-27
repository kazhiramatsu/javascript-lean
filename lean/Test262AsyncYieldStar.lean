import Test262AsyncYieldStarContract
import Test262AsyncYieldStarChunk

/-!
The entire source including its Script mode is bound to the parsed delegate, selected generator and harness callbacks. No optional harness include is enabled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {header body source : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p) (ok : p.check = true)
    (strict : Bool) : Pass strict (script strict source) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,Program.check_iff.mp ok⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.check = true := by
  obtain ⟨ts,p,lexed,parsed,done⟩ := ok
  exact ⟨ts,p,lexed,parsed,Program.check_iff.mpr done⟩

theorem Pass.evidence {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p s t jobs, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      AsyncDelegate.select p.form = some p.form.selection ∧ Post p s t jobs := by
  obtain ⟨ts,p,lexed,parsed,done⟩ := ok
  obtain ⟨s,t,jobs,post⟩ := done.evidence
  exact ⟨ts,p,s,t,jobs,lexed,parsed,AsyncDelegate.selected p.form,post⟩

end JsProof.Test262.AsyncYieldStar
