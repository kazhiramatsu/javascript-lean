import ObjectTemporalMonthCapSpread

/-!
An upper bound valid in every year of every supported provider.
The tabular fallback on each side of the Umm al-Qura interval and
the preceding lunisolar row are part of the bound.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthCap
open Values (Number Text)
open Civil CalendarMonth
open MonthReference (Period Chosen Complete)

variable {s : Civil.System} {z : Year} {y : Int}

theorem table_small {rs : List CalendarData.Row} {first : Int}
    (ok : table rs first y = some z) : small z := by
  unfold table at ok
  split at ok
  · contradiction
  · exact tabular ok

theorem widths_small {ns : List Nat} (all : ns.all (· ≤ 30)) {i n : Nat}
    (hit : width ns i = some n) : n ≤ 30 := by
  induction ns generalizing i with
  | nil => cases i <;> cases hit
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at all
    cases i with
    | zero => cases hit; exact all.1
    | succ j => exact ih all.2 hit

theorem hebrew (t : Int) : small (hebrewYear t) := by
  intro i n hit
  apply widths_small _ hit
  unfold hebrewYear
  dsimp only
  split <;> split <;> split <;> decide

theorem umm_fallback (t : Int) : small (arithmetic .civil t) := by
  intro i n hit
  apply widths_small _ hit
  change ((CalendarYear.Pattern.tabular.widths _).all (· ≤ 30)) = true
  generalize CalendarYear.Pattern.extra _ _ = b
  cases b <;> decide

def cap (s : Civil.System) (c : Code) :=
  match s with
  | .iso => (width (CalendarYear.Pattern.western.widths true) (c.number-1)).getD 0
  | .fixed k => (width (k.pattern.widths true) (c.number-1)).getD 0
  | _ => 30

def Within (s : Civil.System) (z : Year) : Prop :=
  ∀ i n, width z.widths i = some n → n ≤ cap s (z.code (i+1))

theorem arithmetic_cap (k : CalendarYear.Calendar) (t : Int) :
    Within (.fixed k) (arithmetic k t) := by
  intro i n hit
  obtain ⟨j,ok,le⟩ := bound (maximum k.pattern (k.pattern.extra (k.index t))) (i := i) hit
  change n ≤ (width (k.pattern.widths true) i).getD 0
  rw [ok]
  exact le

theorem day_cap (h : s.plan y = some z) : Within s z := by
  unfold System.plan at h
  have hit := MonthBound.guarded h
  cases s with
  | iso =>
    change some (arithmetic .gregory y) = some z at hit
    cases hit
    exact arithmetic_cap .gregory y
  | fixed c =>
    change (if c = .persian then
        (guard (f:=Option) (y < 1502) >>= fun _ => some (arithmetic c y))
      else some (arithmetic c y)) = some z at hit
    split at hit
    · have h' := MonthBound.guarded hit
      cases h'; exact arithmetic_cap c y
    · cases hit; exact arithmetic_cap c y
  | hebrew =>
    change (do
      guard (1 ≤ y)
      guard (tishrei (y+1) - (hebrewYear y).start = ((hebrewYear y).widths.sum : Int))
      pure (hebrewYear y)) = some z at hit
    have h' := MonthBound.guarded (MonthBound.guarded hit)
    cases h'
    exact hebrew y
  | chinese =>
    change (if y = 1899 then some prior else table CalendarData.chinese 1900 y) = some z at hit
    split at hit
    · cases hit; exact expanded (-25892,2733,0)
    · exact table_small hit
  | dangi =>
    change (if y = 1899 then some prior else table CalendarData.dangi 1900 y) = some z at hit
    split at hit
    · cases hit; exact expanded (-25892,2733,0)
    · exact table_small hit
  | umalqura =>
    change (if y < 1300 ∨ y > 1600 then some (arithmetic .civil y)
      else table CalendarData.umm 1300 y) = some z at hit
    split at hit
    · cases hit; exact umm_fallback y
    · exact table_small hit

end JsProof.Objects.Temporal.MonthCap
