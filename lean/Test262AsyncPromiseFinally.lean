import Test262AsyncPromiseFinallyRead
import Test262AsyncPromiseFinallyPost

/-!
The certificate covers both script modes. The helper capability is determined by the chosen profile. Neither the filename nor a choice of expected result is an input to evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse helpers ts = some f ∧ f.Success last

theorem pass {src header body : String} {helpers : Bool} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse helpers ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass helpers strict (JsProof.Test262.script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {helpers strict : Bool} {effective : String} (ok : Pass helpers strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse helpers ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {helpers strict : Bool} {effective : String} (ok : Pass helpers strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse helpers ts = some f ∧
      f.helper = helpers ∧ f.Success last ∧ f.Post last := by
  obtain ⟨ts,f,last,lex,read,done⟩ := ok
  obtain ⟨_,mode⟩ := parse_iff.mp read
  exact ⟨ts,f,last,lex,read,mode,done,done.post⟩

end JsProof.Test262.AsyncPromiseFinally
