import Test262TemporalLeapRead

/-!
Source-bound conversions in both Script modes. The proof records whether an
assertion actually requires temporalHelpers.js and gives a populated heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p ∧
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ TemporalTypes.Clean r w ∧
      Executed strict r p w t ∧ w.extendsHeap t

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Certified helpers strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalLeap
