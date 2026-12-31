import Test262IntlPrecisionPartsRun
import Test262Reflexivity
import Test262Source

/-!
Bind each statement to the source in strict and ordinary Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrecisionParts
open Values Objects


def Pass (deep : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed deep p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {deep : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify deep p = true) (mode : Bool) : Pass deep mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlPrecisionParts
