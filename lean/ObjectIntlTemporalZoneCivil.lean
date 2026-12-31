import ObjectIntlTemporalStylePayload
import ObjectIntlTemporalWallClock

/-!
Temporal §15.6, explicit zone on an en-US formatter. A plain argument
supplies the civil values directly. Neither a Greenwich conversion nor
a Pacific/Apia offset computation is needed. Slots for incomplete dates
retain their default reference day or leap year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalZone
open DatePlain (Shape)
open Temporal (Date Time Payload)

def date (s : Shape) (second : Bool) : Date :=
  let d := if second then 5 else 4
  match s with
  | .monthDay => ⟨1972,8,d⟩
  | .yearMonth => ⟨2021,if second then 9 else 8,1⟩
  | .time => ⟨1970,1,1⟩
  | .dateTime => ⟨2021,8,4⟩
  | .date => ⟨2021,8,d⟩

def time (s : Shape) (second : Bool) : Time :=
  match s with
  | .dateTime | .time => ⟨if second then 23 else 0,30,45,123,456,789⟩
  | _ => {hour:=12}

def value (s : Shape) (second : Bool) : Payload :=
  let d := date s second
  let t := time s second
  match s with
  | .date => .date d
  | .dateTime => .dateTime d t
  | .time => .time t
  | .yearMonth => .yearMonth d
  | .monthDay => .monthDay d

def civil (s second) :=
  TemporalOverlap.withTime (TemporalOverlap.civilDate (date s second)) (time s second)
def ns (s second) := (date s second).utc (time s second)

theorem slots (s second) :
    (value s second).valid = true ∧ (value s second).family = s.family ∧
    TemporalOverlap.wall (value s second) = some (civil s second) := by
  cases s <;> cases second <;> exact ⟨by kernel_rfl,rfl,rfl⟩

theorem clock (zone : Int → Int) (s second) :
    TemporalWall.adjust zone true (ns s second) = ns s second ∧
    ns s second / 1000000 = DatePrimitive.millis (civil s second) ∧
    ns s second % 1000000 = Int.ofNat
      ((time s second).microsecond*1000+(time s second).nanosecond) := by
  cases s <;> cases second <;> exact ⟨rfl,by kernel_rfl,by kernel_rfl⟩

theorem increasing (s) : ns s false < ns s true := by
  cases s <;> decide +kernel

end JsProof.Objects.Intl.TemporalZone
