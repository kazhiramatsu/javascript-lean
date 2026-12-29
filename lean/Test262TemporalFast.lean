import Test262TemporalFastRead

/-!
The callback receives a branded value with own accessors. Its result is
computed from the internal payload. No access to those properties is needed
in either Script mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r p w t ∧ w.extendsHeap t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalFast
