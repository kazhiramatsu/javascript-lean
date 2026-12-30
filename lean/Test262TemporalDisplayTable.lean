import Test262TemporalDisplayTableBody

/-!
Both Script modes use the exact table, the order of allocations,
the corresponding receiver addresses and the invocation sequence.
Require witnesses for the heap and intrinsic lookup assumptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w : World Unit, Live r (site p.family) w ∧ Pristine r fn w ∧
      ∃ t, Executed strict r fn p w t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have pass : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,pass,realized pass⟩

end JsProof.Test262.TemporalDisplayTable
