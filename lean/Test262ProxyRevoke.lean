import Test262ProxyRevokeRead
import Test262Reflexivity

/-!
A strict test Script and a separately parsed non-strict function.
No proper tail call is taken in the admitted execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRevoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (strict : Bool) (effective : String) : Prop :=
  strict = true ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧ Linked ts p ∧ Observed p

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) : Pass true (script true src) :=
  ⟨rfl,_,_,lexedWith lexAll bind comment lex true,linked read,verified yes⟩

end JsProof.Test262.ProxyRevoke
