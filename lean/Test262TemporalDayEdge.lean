import Test262TemporalDayEdgeExecute

/-!
Attach the verified sequence and a concrete witness heap to the complete Script source in each mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}
open IntrinsicOwn (HasSlot)
open TemporalBuiltin (ValueSlot)
open ISO.Bounds (zoneNS)
open TemporalRoundGuard (Trace trace Argument)
open TemporalInvalid (caught)
variable {e : Env} {strict : Bool}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts g, LexedWith lexAll strict effective ts ∧ parse ts = some g ∧ Verified strict g ∧
    ∃ z, Executed strict initial world g z ∧ world.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have good : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,good,good possible⟩

end JsProof.Test262.TemporalDayEdge
