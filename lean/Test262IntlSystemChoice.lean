import Test262IntlSystemChoiceRun
import Test262Reflexivity
import Test262Source

/-!
Carry both half-tests and both Script modes into the source theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSystemChoice
open Values Objects


def Pass (usesIncludes : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed usesIncludes p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {usesIncludes : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify usesIncludes p = true) (mode : Bool) : Pass usesIncludes mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSystemChoice
