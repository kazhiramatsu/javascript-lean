import Test262IntlPreferenceRead
import Test262IntlPreferenceProgram

/-!
Source binding for both the mandatory and optional locale extension keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


def Pass (feature : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed feature p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {feature : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify feature p = true) (mode : Bool) : Pass feature mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlPreference
