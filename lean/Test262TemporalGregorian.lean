import Test262TemporalGregorianRun

/-!
Read one complete Script with a Gregorian constructor and getter.
The constructor either occurs inline or initializes a fresh const
whose read supplies the getter's receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalGregorian
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalAccessor (Row Realm Source Site Live Lookup)
open Objects.Temporal.Gregorian (Zone)
open Projection (Scalar)

abbrev Tokens := TemporalAccessor.Tokens
abbrev lexAll := TemporalAccessor.lexAll

def parse (ts : Tokens) : Option Program := do
  let (a,[]) ← TemporalAccessor.Parse.row ts | none
  if let some name := a.binding then
    guard (JsProof.Test262.Realm.scriptIdentifier name)
    guard (!["Temporal","assert","arguments","eval"].contains name)
  return a

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ (r : Realm) (w : World Unit), ∃ i t τ, Live r p.site w ∧
      Executed strict r p {} w t (fun _ => none) τ i

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,nonempty proof⟩

end JsProof.Test262.TemporalGregorian
