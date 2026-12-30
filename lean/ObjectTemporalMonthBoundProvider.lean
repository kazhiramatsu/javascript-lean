import ObjectTemporalMonthBoundShape

/-!
Check insertion points throughout the three finite tables. Fixed
calendars and Hebrew years follow from the shapes of their arithmetic
rules. Outside a table, the same proof covers each supported fallback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthBound
open Values (Number Text)
open Civil

variable {s : Civil.System} {z : Year} {y : Int}

theorem rows {rs : List CalendarData.Row} {n : Nat} (all : rs.all (entry s))
    (hit : rowAt rs n = some z) : Shape s z := by
  induction rs generalizing n with
  | nil => rw [rowAt] at hit; cases hit
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases n with
    | zero =>
      rw [rowAt] at hit
      cases hit
      exact row_shape all.1
    | succ n => exact ih all.2 hit

theorem table_shape {rs : List CalendarData.Row} {first : Int} (all : rs.all (entry s))
    (ok : table rs first y = some z) : Shape s z := by
  unfold table at ok
  split at ok
  · contradiction
  · exact rows all ok

theorem chinese : CalendarData.chinese.all (entry .chinese) = true := by rfl
theorem dangi : CalendarData.dangi.all (entry .dangi) = true := by rfl
theorem umm : CalendarData.umm.all (entry .umalqura) = true := by rfl

theorem guarded {condition : Prop} [Decidable condition] {step : Unit → Option Year}
    (hit : (guard condition >>= step) = some z) : step () = some z := by
  unfold guard at hit
  split at hit
  · exact hit
  · cases hit

theorem plan (h : s.plan y = some z) : Shape s z := by
  unfold System.plan at h
  have hit := guarded h
  cases s with
  | iso =>
    change some (arithmetic .gregory y) = some z at hit
    cases hit
    exact arithmetic_shape .gregory y
  | fixed c =>
    change (if c = .persian then
        (guard (f:=Option) (y < 1502) >>= fun _ => some (arithmetic c y))
      else some (arithmetic c y)) = some z at hit
    split at hit
    · have h' := guarded hit
      cases h'; exact arithmetic_shape c y
    · cases hit; exact arithmetic_shape c y
  | hebrew =>
    change (do
      guard (1 ≤ y)
      guard (tishrei (y+1) - (hebrewYear y).start = ((hebrewYear y).widths.sum : Int))
      pure (hebrewYear y)) = some z at hit
    have h' := guarded (guarded hit)
    cases h'
    exact hebrew_shape y
  | chinese =>
    change (if y = 1899 then some prior else table CalendarData.chinese 1900 y) = some z at hit
    split at hit
    · cases hit; rfl
    · exact table_shape chinese hit
  | dangi =>
    change (if y = 1899 then some prior else table CalendarData.dangi 1900 y) = some z at hit
    split at hit
    · cases hit; rfl
    · exact table_shape dangi hit
  | umalqura =>
    change (if y < 1300 ∨ y > 1600 then some (arithmetic .civil y)
      else table CalendarData.umm 1300 y) = some z at hit
    split at hit
    · cases hit; exact arithmetic_shape .civil y
    · exact table_shape umm hit

end JsProof.Objects.Temporal.MonthBound
