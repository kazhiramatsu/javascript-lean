import Test262TemporalRecordParse

/-!
Source-bound calendar argument conversions, including post-write errors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalRecord
