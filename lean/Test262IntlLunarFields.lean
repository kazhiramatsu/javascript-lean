import Test262IntlLunarFieldsRead
import Test262Reflexivity
import Test262Source

/-!
Bind both Script modes to the exact observed source and its calendar requirements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarFields
open Values (Text Number)
open Objects


def Pass (temporal : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed temporal p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {temporal : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify temporal p = true) (mode : Bool) : Pass temporal mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLunarFields
