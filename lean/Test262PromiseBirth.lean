import Test262PromiseBirthProgram
import Test262PromiseBirthRead

/-!
Every required mode has a successful execution over the exact script, including the configured prepended strict directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
def parse (ts : Tokens) : Option Program := Read.capture ts <|> Read.trials ts

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success strict p t

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (mode : required.includes strict = true) :
    Pass strict (script strict src) := by
  obtain ⟨last,success⟩ := check_iff.mp ok strict mode
  exact ⟨ts,p,last,lexedWith lexAll bind comment tokens strict,parsed,success⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.verify strict = true := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,lex,parsed,verify_iff.mpr ⟨last,success⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p last, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Success strict p last ∧ Post p last := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,last,lex,parsed,success,success.post⟩

end JsProof.Test262.PromiseBirth
