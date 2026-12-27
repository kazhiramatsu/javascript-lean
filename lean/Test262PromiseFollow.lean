import Test262PromiseFollowRead
import Test262PromiseFollowRun

/-!
The supplied decomposition and interpreter result are independently checked in the kernel. The successful Script claim is valid in both required modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success strict p t

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,success⟩ := check_iff.mp ok strict
  exact ⟨ts,p,last,lexedWith lexAll bind comment tokens strict,parsed,success⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.verify strict = true := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,lex,parsed,verify_iff.mpr ⟨last,success⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p last, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Success strict p last ∧ Post strict p last := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,last,lex,parsed,success,success.post⟩

end JsProof.Test262.PromiseFollow
