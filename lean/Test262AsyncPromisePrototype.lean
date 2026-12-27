import Test262AsyncPromisePrototypeRead
import Test262AsyncPromisePrototypePost

/-!
The two Script modes agree on this fragment. Callbacks never inspect this or assign to a non-writable property. The finally deletion is validated to succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (JsProof.Test262.script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.valid = true ∧ f.Success last ∧ f.Post last := by
  obtain ⟨ts,f,last,lex,read,done⟩ := ok
  exact ⟨ts,f,last,lex,read,(parse_iff.mp read).2,done,done.post⟩

end JsProof.Test262.AsyncPromisePrototype
