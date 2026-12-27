import Test262AsyncGeneratorRequestsProgram
import Test262AsyncGeneratorRequestsParse

/-!
Only the awaited client has the asyncHelpers.js include. The source adapter selects this mode before evaluating the body. The compiled fragments observe neither receiver substitution nor duplicate sloppy bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse helper ts = some p ∧ p.Passes

theorem pass {header body source : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse helper ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass helper strict (script strict source) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,p.check_iff.mp ok⟩

theorem pass_iff {helper strict : Bool} {effective : String} :
    Pass helper strict effective ↔ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse helper ts = some p ∧ p.check = true := by
  constructor
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mpr ok⟩
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mp ok⟩

theorem Pass.evidence {helper strict : Bool} {source : String} (ok : Pass helper strict source) :
    ∃ ts p s js t, LexedWith lexAll strict source ts ∧ parse helper ts = some p ∧
      p.helper = helper ∧ Evidence p s js t := by
  obtain ⟨ts,p,lexed,read,success⟩ := ok
  obtain ⟨s,js,t,proof⟩ := Program.evidence success
  exact ⟨ts,p,s,js,t,lexed,read,parsed read,proof⟩

end JsProof.Test262.AsyncGeneratorRequests
