import Test262IntlInertKeysRun
import Test262Reflexivity
import Test262Source

/-!
Bind each statement to the source in strict and ordinary Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInertKeys
open Values Objects


def Pass (date : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed date p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {date : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify date p = true) (mode : Bool) : Pass date mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlInertKeys
