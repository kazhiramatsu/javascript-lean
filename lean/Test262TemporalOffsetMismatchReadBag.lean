import Test262TemporalOffsetMismatchCase

/-!
Calendar defaults and field reads on the same object. Exact numeric
conversions follow the sorted property order. In particular the offset
string is read before the zone and the year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict later : Bool} {v : V} {x y : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : Action} {fn : ObjectId} {obj : CivilBag}

open TemporalTypes (Access Seen Stored)

structure Examined (w : World S) (k : ObjectId) (obj : CivilBag) : Prop where
  first : Access w k obj.bag TemporalOffsetTypes.prior .proceed
  offset : Seen w k .offset (some (.text obj.offset))
  second : Access w k obj.bag [.second] .proceed
  zone : Seen w k .timeZone (some (.text obj.zone))
  last : Access w k obj.bag [.year] .proceed
  calendar : Seen w k .calendar none
  year : Seen w k .year (some (.int obj.civil.date.year))
  month : Seen w k .month (some (.int obj.civil.date.month))
  day : Seen w k .day (some (.int obj.civil.date.day))
  hour : Seen w k .hour (obj.civil.hour.map (fun n => .int n))
  minute : Seen w k .minute (obj.civil.minute.map (fun n => .int n))
  absent : ∀ q, q ∈ [Part.microsecond,.millisecond,.monthCode,.nanosecond,.second] →
    Seen w k q none
  disagree : OffsetMismatch.interpret obj.fields = some .mismatch
  reject : Rejected obj.fields

theorem examined (h : TemporalTypes.Clean r w) (stored : Stored r obj.bag k w)
    (ok : obj.check = true) : Examined w k obj := by
  simp only [CivilBag.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pre,post⟩,diff⟩ := ok
  have bad : denied obj.fields = true := by unfold denied;rw [diff]
  have scan : TemporalTypes.scan obj.bag [.second] = some .proceed := by
    rcases obj with ⟨⟨date,_|hour,_|minute⟩,offset,zone⟩ <;> rfl
  have tail : TemporalTypes.scan obj.bag [.year] = some .proceed := by
    rcases obj with ⟨⟨date,_|hour,_|minute⟩,offset,zone⟩ <;> exact post
  refine ⟨TemporalTypes.access stored h pre,stored.read h .offset,TemporalTypes.access stored h scan,
    stored.read h .timeZone,TemporalTypes.access stored h tail,?_,?_,?_,?_,?_,?_,?_,diff,
    OffsetMismatch.rejected bad⟩
  all_goals
    rcases obj with ⟨⟨date,_|hour,_|minute⟩,offset,zone⟩
  all_goals
    first
    | exact stored.read h .calendar
    | exact stored.read h .year
    | exact stored.read h .month
    | exact stored.read h .day
    | exact stored.read h .hour
    | exact stored.read h .minute
    | intro q mem
      simp only [List.mem_cons,List.not_mem_nil] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | last
      · exact stored.read h .microsecond
      · exact stored.read h .millisecond
      · exact stored.read h .monthCode
      · exact stored.read h .nanosecond
      · exact stored.read h .second
      · cases last

end JsProof.Test262.TemporalOffsetMismatch
