import ObjectIntlTemporalWallPattern

/-!
A range time can contain the needle 2:00 as a suffix of 12:00 before
the Los Angeles hour. Exhibit an occurrence at the intended clock as
well. Prove the excluded substring absent independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open Values (Text)
open Strings.Occurrence (At)
open Options (ascii)

def front (s : Site) : List NumberSpan.Item :=
  if s.kind = .time then []
  else calendar (civil s.kind .la) .finish ++ [part .finish "literal" (ascii ", ")]

def position (pair : Bool) (s : Site) :=
  match s.city with
  | .apia => 3
  | .la =>
    (if pair then (render (block .wall s .apia .start)).length + separator.value.length
      else 0) + (render (front s)).length

theorem located (pair s) : At (text .wall pair s) s.seek (position pair s) := by
  unfold At
  cases pair <;> cases s <;> decide +kernel

theorem found (pair s) : included (text .wall pair s) s.seek = .flag true := by
  rw [included,Strings.Search.answer]
  apply congrArg Values.Datum.flag
  apply (Strings.Search.matches_any _).mpr
  rw [Strings.Search.nan]
  exact ⟨_,Nat.zero_le _,located pair s⟩

def suitable : Text → Bool
  | [] => true
  | x::xs => decide (x = 51 → xs.head? = some 48 ∨ xs.head? = some 47) && suitable xs

theorem safe {xs} (ok : suitable xs = true) : Context xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [suitable,Bool.and_eq_true] at ok
    exact ⟨of_decide_eq_true ok.1,ih ok.2⟩

theorem ruledOut (pair s) : included (text .wall pair s) s.avoid = .flag false := by
  apply omitted
  apply safe
  cases pair <;> cases s <;> kernel_rfl

-- These last three facts refer only to the counterfactual reading.
-- The first day failure prevents the other probes in the original.
theorem firstWrong (pair) :
    included (text .shift pair .day) (ascii "30") = .flag false ∧
    find pair City.apia (rows .shift pair .day) = some (ascii "31") := by
  cases pair <;> constructor <;> kernel_rfl

theorem laterWrong :
    included (text .shift true .hour) (ascii "2:00") = .flag true ∧
    included (text .shift true .hour) (ascii "3:00") = .flag true ∧
    find true .la (rows .shift true .hour) = some (ascii "3") := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem unchanged (pair) : rows .shift pair .time = rows .wall pair .time := by
  cases pair <;> rfl

end JsProof.Objects.Intl.TemporalWall
