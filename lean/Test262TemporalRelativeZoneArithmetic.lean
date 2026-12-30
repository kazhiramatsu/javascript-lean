import Test262TemporalRelativeZoneCase

/-!
Calendar alignment and the exact result for any accepted time zone.
Keep the applied offset in both instants, including numeric zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {m : Method} {x : Text} {strict bad : Bool} {q : Zone}

def localValue (d : Civil) : Payload := .dateTime d.date d.clock

/-- The receiver denotes one year. Both calendar additions start at
midnight on the second day of May, with no date clipping or clock
remainder. The projected month difference lifts back to the *same*
instant under the original fixed offset. -/
structure Difference (q : Zone) : Prop where
  bounded : ZoneString.bounded q
  valid : validInstant (start.ns q) = true ∧ validInstant (finish.ns q) = true
  year : Add.Added (localValue start) false one (localValue finish)
  zero : Add.Added (localValue start) false {} (localValue start)
  months : Exact.Result false .month (.yearMonth start.date) (.yearMonth finish.date) twelve
  reapply : Add.Added (localValue start) false twelve (localValue finish)
  positive : start.ns q < finish.ns q
  exact : finish.ns q + zoneNS q = finish.date.utc finish.clock

theorem difference (h : Convert w i start x (.valid q)) (endOK : validInstant (finish.ns q) = true) :
    Difference q := by
  cases h with
  | accepted _ _ bound _ _ _ init _ =>
    refine ⟨bound,⟨init,endOK⟩,Add.computed (by rfl),Add.computed (by rfl),
      Exact.computed (by rfl),Add.computed (by rfl),?_,TemporalZoneBag.recover⟩
    exact Int.sub_lt_sub_right (by decide : start.date.utc start.clock < finish.date.utc finish.clock) _

def number (n : Nat) (v : V) :=
  v = Value.primitive (.number (.ofNat n)) ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074)

inductive Returned (r : Realm) (w : World S) : Method → V → World S → Prop where
  | compare : number 1 value → Returned r w .compare value w
  | total : number 12 value → Returned r w .total value w
  | round {id : ObjectId} {z : World S} : Created r w (duration twelve) id z → Held r z (duration twelve) id →
      Returned r w .round (.object id) z

theorem complete (r : Realm) (w : World S) (m : Method) (proof : Difference q) :
    ∃ value z, Returned r w m value z ∧ w.extendsHeap z := by
  cases m with
  | compare => exact ⟨_,_,.compare ⟨rfl,by rfl⟩,World.unchanged _⟩
  | total => exact ⟨_,_,.total ⟨rfl,by rfl⟩,World.unchanged _⟩
  | round =>
    obtain ⟨i,z,fresh,held,more⟩ := TemporalRound.create (p := duration twelve) r w proof.months.valid
    exact ⟨_,_,.round fresh held,more⟩

end JsProof.Test262.TemporalRelativeZone
