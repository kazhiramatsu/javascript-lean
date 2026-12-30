import Test262TemporalDurationTablesObservation

/-!
Extend the existing constructor and getter realm with ordinary array
and function prototypes. Subsequent allocations preserve the original
receiver, its method and the clean lookup chain for property bags.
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

def site (f : Family) (sub : Bool) : Site := ⟨f,if sub then .subtract else .add⟩

structure Context (r : Realm) (fn i : ObjectId) (x : Payload) (sub : Bool)
    (w : World S) : Prop where
  origin : Ambient r (site x.family sub) w
  clean : Pristine r fn w
  receiver : Stored r w i x

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}

theorem Context.keep (h : Context r fn i x sub w) (ext : w.extendsHeap t) :
    Context r fn i x sub t :=
  ⟨h.origin.keep ext,h.clean.preserved ext,h.receiver.keep ext⟩

theorem possible (s : Site) :
    ∃ r fn, ∃ w : World Unit, Ambient r s w ∧ Pristine r fn w := by
  let base := TemporalDurationString.Example.world s
  let extra : Object := {prototype := some 1}
  let a := base.push extra none
  let r := { TemporalDurationString.Example.realm s with arrayProto := 10 }
  have h := (TemporalDurationString.Example.ambient s).keep
    (World.append (base.push_preserves extra none) (a.push_preserves extra none))
  exact ⟨r,11,a.push extra none,⟨⟨h.live.first,h.live.second,h.live.method,h.live.callable,
    h.live.error⟩,h.getter⟩,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨extra,rfl,rfl,fun _ => rfl⟩,
      ⟨extra,rfl,rfl,fun _ => rfl⟩⟩⟩

end JsProof.Test262.TemporalDurationTables
