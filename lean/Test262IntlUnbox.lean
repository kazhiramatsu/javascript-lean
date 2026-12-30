import Test262IntlUnboxRead

/-!
Every rejection and every equality assertion, each conversion performed while constructing the diagnostics and both Script modes are derived from the same parsed table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


def verify (t : Test) := (invalid t).all (check t)
def Passed (t : Test) := ∀ prior, Symbols.Earlier prior → Ran t prior
theorem verified {t} (_ : verify t = true) : Passed t := fun _ ok => run t ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlUnbox
