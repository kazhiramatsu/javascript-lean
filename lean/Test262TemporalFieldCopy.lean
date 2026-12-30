import Test262TemporalFieldCopyRead

/-!
Successful partial field updates for seven Temporal families. Bind the original source to the selected harness and prove both Script modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def Certified (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.helper = helper ∧
    Verified strict p ∧
    ∃ z, Executed strict p {} (world p.initial.family) z

theorem prove {helper : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (which : p.helper = helper)
    (strict : Bool) : Certified helper strict (script strict src) := by
  have v : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,which,v,realized v⟩

end JsProof.Test262.TemporalFieldCopy
