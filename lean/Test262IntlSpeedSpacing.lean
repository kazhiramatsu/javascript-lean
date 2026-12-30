import Test262IntlSpeedSpacingRun
import Test262Reflexivity
import Test262Source

/-!
Bind both complete Script modes to a universally quantified spacing theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeedSpacing
open Values Objects


def Pass (parts : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed parts p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {parts : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify parts p = true) (mode : Bool) : Pass parts mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSpeedSpacing
