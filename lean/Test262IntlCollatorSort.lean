import Test262IntlCollatorSortRun
import Test262Reflexivity
import Test262Source

/-!
Bind the complete Script and both strictness variants to the matched comparison flow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorSort
open Values Objects


def Pass (locale : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed locale p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {locale : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify locale p = true) (mode : Bool) : Pass locale mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlCollatorSort
