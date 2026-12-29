import ObjectStringFieldPrefix
import ObjectDateDisplay

/-! The year is signed for negative values and padded to at least
four digits. A UTC time display appends a clock, and a local display
may append a zone name containing any further spaces. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Dates.Display
open Values (Text)
open Strings.FieldPrefix (clean Fourth fourth line)

def plain (f : Fields) :=
  clean f.weekday && clean (f.weekday ++ [44]) && clean f.month && clean f.day && clean f.year

def hasYear : Style → Bool
  | .clock => false
  | _ => true

theorem calendar_fields (f : Fields) :
    f.localDate = line f.weekday f.month f.day f.year none := by
  rw [Fields.localDate,line,Strings.FieldPrefix.ending,List.append_nil]
  repeat rw [List.append_assoc]
  rfl

theorem full_fields (f : Fields) (tz : Option Text) :
    spell f tz .full = line f.weekday f.month f.day f.year (some (f.clock ++ zone tz)) := by
  rw [spell,Fields.localDate,line]
  repeat rw [List.append_assoc]
  rfl

theorem utc_fields (f : Fields) (tz : Option Text) :
    spell f tz .universal = line (f.weekday ++ [44]) f.day f.month f.year (some f.clock) := by
  rw [spell,Fields.utcDate,line]
  repeat rw [List.append_assoc]
  rfl

theorem fourth_year {f m} (ok : plain f = true) (dated : hasYear m = true)
    (tz : Option Text) : Fourth (spell f tz m) f.year := by
  rw [plain,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨d,sep⟩,month⟩,day⟩,year⟩ := ok
  cases m with
  | clock => cases dated
  | full => exact fourth (full_fields f tz) d month day year
  | calendar => exact fourth (calendar_fields f) d month day year
  | universal => exact fourth (utc_fields f tz) sep day month year

end JsProof.Objects.Dates.Display
