import Test262ProxyEnumerateRead
import Test262ProxyEnumerateCheck
import Test262Reflexivity

/-!
Raw Script evidence for the two observable order choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEnumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Boundary p

theorem diagnoseBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Diagnostic mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,boundary done⟩
end JsProof.Test262.ProxyEnumerate
