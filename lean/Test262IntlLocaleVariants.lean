import Test262IntlLocaleVariantsRun
import Test262IntlLocaleVariantsRead
import Test262Source
import Test262Reflexivity

/-!
Connect both Script modes and their complete effective inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleVariants
open Values Objects


def Pass (both : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed both p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {both : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify both p = true) (mode : Bool) : Pass both mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLocaleVariants
