import Test262IntlLocaleDirectionRead
import Test262Source

/-!
The same grammar binds positive controls and first-assertion differences to both whole inputs. The observed left-default model is retained separately from the CLDR/ECMA reference semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleDirection
open Values Objects


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLocaleDirection
