import ObjectTemporalCivilDate

/-!
A common year's month count bounds the numeric part of every code.
Leap months introduce one extra ordinal and reuse an existing number.
The insertion point is calendar-specific.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthBound
open Values (Number Text)
open Civil

def size : Civil.System → Nat
  | .fixed c => c.pattern.months
  | _ => 12

def permitted (s : Civil.System) (after : Nat) : Bool :=
  match s with
  | .chinese | .dangi => decide (1 ≤ after ∧ after ≤ 12)
  | .hebrew => decide (after = 5)
  | _ => false

def Shape (s : Civil.System) (z : Year) : Prop :=
  match z.leapAfter with
  | none => z.widths.length = size s
  | some n => z.widths.length = size s + 1 ∧ n ≤ size s ∧ permitted s n

theorem arithmetic_shape (c : CalendarYear.Calendar) (y : Int) :
    Shape (.fixed c) (arithmetic c y) :=
  CalendarYear.count _ _

theorem hebrew_shape (y : Int) : Shape .hebrew (hebrewYear y) := by
  unfold Shape hebrewYear
  dsimp only
  by_cases h : monthsBefore (y+1) - monthsBefore y = 13
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨rfl,by decide,by decide⟩
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

def entry (s : Civil.System) (r : CalendarData.Row) : Bool :=
  decide (size s = 12) && (decide (r.2.2 = 0) || (decide (r.2.2 ≤ 12) && permitted s r.2.2))

theorem row_shape {s : Civil.System} {r : CalendarData.Row} (h : entry s r) :
    Shape s (expand r) := by
  have count := month_count r
  unfold Shape
  rw [entry,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases r with ⟨a,b,n⟩
  have size12 := h.1
  rcases h.2 with zero | leap
  · change n = 0 at zero
    subst n
    exact count.trans size12.symm
  · by_cases zero : n = 0
    · subst n
      exact count.trans size12.symm
    · have eq : (expand (a,b,n)).leapAfter = some n := ite_eq_right zero
      rw [eq] at count ⊢
      exact ⟨count.trans (congrArg Nat.succ size12.symm),size12.symm ▸ leap.1,leap.2⟩

end JsProof.Objects.Temporal.MonthBound
