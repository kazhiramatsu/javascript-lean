import Test262TemporalWallLimitRun

/-!
Diagnostic only. A missing premise in draft gap handling must not be counted as an unconditional standard conformance proof. The separate guarded interpretation has an installed-heap witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}
variable {s : Site} {p : Program} {policy : Policy} {ignore : Bool}
open TemporalBuiltin (Resolved)
open TemporalInvalid (New Ready Invoked)

def Diagnostic (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Initial r fn p.site w ∧ Executed strict r fn w z p

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict src) := by
  have h := verified ok strict
  obtain ⟨_,actual⟩ := realized h
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,h,_,_,_,_,witness _,actual⟩

end JsProof.Test262.TemporalWallLimit
