import Test262AsyncGeneratorQueueProgram
import Test262AsyncGeneratorQueueRead

/-!
One closed script, one generator, an optional native promise and serial nested clients. There is no dynamic name resolution, custom prototype, changing species, thenable, reentrant submission or arbitrary callback body. None of the admitted operations inspect sloppy receiver substitution. Both script modes therefore use the same interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {header body source : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict source) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,p.check_iff.mp ok⟩

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse ts = some p ∧ p.check = true := by
  constructor
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mpr ok⟩
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mp ok⟩

theorem Pass.evidence {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p c js s, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Evidence p c js s := by
  obtain ⟨ts,p,lexed,read,success⟩ := ok
  obtain ⟨c,js,s,proof⟩ := Program.evidence success
  exact ⟨ts,p,c,js,s,lexed,read,proof⟩

end JsProof.Test262.AsyncGeneratorQueue
