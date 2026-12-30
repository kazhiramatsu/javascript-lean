import Test262IntlOptionsRead
import Test262IntlOptionsRun
import Test262Reflexivity

/-!
The exact Script and both strictness variants are bound to the getter proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptions
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (path : Route) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed path p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {path : Route}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify path p = true) (mode : Bool) : Pass path mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlOptions
