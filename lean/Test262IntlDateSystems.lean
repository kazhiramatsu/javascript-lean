import Test262IntlDateSystemsRun
import Test262Source
import Test262Reflexivity

/-!
Both branches remain tied to the complete script in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateSystems
open Values (Text Number)
open Objects


def Pass (usesIncludes : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed usesIncludes p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {usesIncludes : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify usesIncludes p = true) (mode : Bool) : Pass usesIncludes mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlDateSystems
