import Test262ProxyInspectScript
import Test262ProxyInspectCheck
import Test262Reflexivity

/-!
Source certificates for descriptor definition and inspection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (support : Support) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed support p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {support : Support}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify support p = true) (mode : Bool) : Pass support mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.ProxyInspect
