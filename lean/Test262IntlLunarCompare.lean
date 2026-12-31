import Test262IntlLunarCompareRun
import Test262Reflexivity
import Test262Source

/-!
Bind both mode variants to the complete comment header and source body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCompare
open Values (Text Number)
open Objects


def Pass (lunar : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed lunar p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {lunar : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify lunar p = true) (mode : Bool) : Pass lunar mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLunarCompare
