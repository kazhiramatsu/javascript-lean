import Test262IntlOrderObserverRun
import Test262Reflexivity

/-!
Both modes and the whole observer log are bound to the parsed helper call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrderObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (plural : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed plural p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {plural : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify plural p = true) (mode : Bool) : Pass plural mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlOrderObserver
