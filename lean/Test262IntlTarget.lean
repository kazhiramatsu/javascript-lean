import Test262IntlTargetRead
import Test262IntlTargetRun
import Test262Reflexivity

/-!
The raw Script proves an exact zero-or-one foreign realm requirement, independent of strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (remote : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed remote p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {remote : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify remote p = true) (mode : Bool) : Pass remote mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlTarget
