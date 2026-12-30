import Test262TemporalDurationTablesRealm

/-!
Destructure each pair before resolving the method. The receiver
must pass its brand check. The converted duration and final payload
occupy different fresh slots. Reading the result uses the helper or
the inherited, brand-checked epoch getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

structure Call (strict : Bool) (r : Realm) (i : ObjectId) (x : Payload) (sub : Bool)
    (ans : Expect) (a : Source) (v : V) (w t : World S)
    (d : Duration) (y : Payload) (k j : ObjectId) (u : World S) : Prop where
  lookup : MemberLookup r (site x.family sub) w i
  enter : Enters (site x.family sub) w i [v]
  argument : Converted w a v d
  duration : Make r w (.duration d) k u
  computation : Evaluation x sub a ans d y
  output : Make r u y j t
  fresh : k ≠ j
  binding : Bound strict "result" (.object j)
  checked : Observed r (site x.family sub) t (.object y) (.object j) ans

def Visit (strict : Bool) (r : Realm) (i : ObjectId) (x : Payload) (sub : Bool) (ans : Expect)
    (row : Row) (pair : V) (w t : World S) :=
  ∃ p v d y k j u, pair = .object p ∧ Destructure w p v (label row) ∧
    Bound strict "arg" v ∧ Bound strict "descr" (label row) ∧
    Call strict r i x sub ans row.arg v w t d y k j u

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}
variable {ans : Expect}

theorem visit (strict : Bool) (h : Context r fn i x sub w) (ready : Unpack r fn w row v)
    (ok : accepted x sub ans row = true) :
    ∃ t, Visit strict r i x sub ans row v w t ∧ w.extendsHeap t := by
  obtain ⟨arg,p,pair,found,items⟩ := ready
  obtain ⟨d,y,ev⟩ := evaluated ok
  obtain ⟨k,u,make,stored,ext⟩ := TemporalDurationString.make_duration r w ev.valid
  obtain ⟨j,t,fresh,state,more⟩ := TemporalDurationString.allocate r u ev.move.valid
  have wt := World.append ext more
  have different : k ≠ j := by
    intro eq
    have notYet := fresh.created.2.1
    rw [← eq,stored.node] at notYet
    cases notYet
  have proto : (site x.family sub).op.proto = true := by cases sub <;> rfl
  have lookup := h.receiver.ready.method h.origin.live proto
  have enter : Enters (site x.family sub) w i [arg] := TemporalInvalid.enters h.receiver.ready _
  have matched := observed (h.origin.keep wt) (.object state ev.move.family) ev.result
  exact ⟨t,⟨p,arg,d,y,k,j,u,pair,destructure items,bound _ _ _,bound _ _ _,
    lookup,enter,converted h.clean found ev.read,make,ev,fresh,different,bound _ _ _,matched⟩,wt⟩

end JsProof.Test262.TemporalDurationTables
