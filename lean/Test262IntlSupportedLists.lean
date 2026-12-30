import Test262IntlSupportedListsRows
import Test262IntlSupportedListsHelper
import Test262Reflexivity

/-!
The same source obligation is independent of each service's supported languages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedLists
open Values Objects


def Passed (p : Program) := Helper ∧ Observed p
theorem verified {p} (ok : verify p = true) : Passed p := ⟨helper,observed ok⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSupportedLists
