import Test262IntlLocaleLookupRead
import Test262IntlLocaleLookupWitness
import Test262Source
import Test262Reflexivity

/-!
Bind each profile and schedule to the complete Script in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLookup
open Values Objects


def Pass (kind : Scope) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed kind p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {kind : Scope}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify kind p = true) (mode : Bool) : Pass kind mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLocaleLookup
