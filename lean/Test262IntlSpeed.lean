import Test262IntlSpeedRun
import Test262Reflexivity
import Test262Source

/-!
Bind the visible method and the entire Script under both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


def Pass (style : Style) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed style p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {style : Style}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify style p = true) (mode : Bool) : Pass style mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSpeed
