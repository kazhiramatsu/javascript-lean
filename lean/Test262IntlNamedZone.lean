import Test262IntlNamedZoneRun
import Test262Reflexivity
import Test262Source

/-!
Bind the selected edition and its observation to each mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNamedZone
open Values (Text Number)
open Objects


def Pass (path : Lane) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed path p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {path : Lane}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify path p = true) (mode : Bool) : Pass path mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlNamedZone
