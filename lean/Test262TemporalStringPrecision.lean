import Test262TemporalStringPrecisionRead

/-!
Link the display-option semantics and realm execution to the original
Script in each of the two modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.StringPrecision (Setting annotation printValue Printed)
open TemporalInvalid (Realm Site Ready Live)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalLex (Reader take word string endTest)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w : World Unit, Live r (site p.input.family) w ∧ Pristine r fn w ∧
      ∃ v i u t, Executed strict r fn w p v i u t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalStringPrecision
