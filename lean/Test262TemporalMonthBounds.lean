import Test262TemporalMonthMessage

/-!
The accepted set is characterized by all the month indices actually
visited, including the strict upper bound in an array-length loop.
Both rows must run. No expectation can be inferred from a missing slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open CalendarMonth (width)
open CalendarSpan (valid)
open CountedLoop (checks checks_iff)

def Program.test (p : Program) (r : Row) (m : Nat) :=
  valid p.calendar p.kind r.year (m-1) &&
    match p.expected r m with
    | some n => decide (0 < n ∧ width (p.calendar.widths r.year) (m-1) = some n)
    | none => false

def Good (p : Program) (r : Row) (m : Nat) :=
  valid p.calendar p.kind r.year (m-1) = true ∧ ∃ n, p.expected r m = some n ∧
    0 < n ∧ width (p.calendar.widths r.year) (m-1) = some n

def Row.fits (r : Row) :=
  r.year < Arrays.maxLength ∧ r.cells.length ≤ Arrays.maxLength

instance (r : Row) : Decidable r.fits := by unfold Row.fits;infer_instance

def Program.range (p : Program) (r : Row) :=
  r.fits ∧ 1 < p.stop r ∧ p.stop r ≤ 14

instance (p : Program) (r : Row) : Decidable (p.range r) := by unfold Program.range;infer_instance

def Shape (p : Program) :=
  match p.source with
  | .entries => True
  | .computed => p.limit.isSome = true
  | .condition d a b c =>
    p.limit.isSome = true ∧ d ≤ 2^53 ∧ a ≤ 2^53 ∧ b ≤ 2^53 ∧ c ≤ 2^53

instance (p : Program) : Decidable (Shape p) := by
  unfold Shape
  cases p.source <;> infer_instance

def Bounds (p : Program) :=
  Shape p ∧ p.a.year < p.b.year ∧ p.range p.a ∧ p.range p.b

instance (p : Program) : Decidable (Bounds p) := by unfold Bounds;infer_instance

def Program.rowOK (p : Program) (r : Row) :=
  checks (p.test r) 1 (p.stop r - 1)

def check (p : Program) := p.known && (decide (Bounds p) && (p.rowOK p.a && p.rowOK p.b))

variable {p : Program} {r : Row} {m : Nat}

theorem one : p.test r m = true ↔ Good p r m := by
  rw [Program.test,Bool.and_eq_true,Good]
  cases p.expected r m with
  | none =>
    constructor
    · rintro ⟨_,h⟩;cases h
    · rintro ⟨_,_,h,_⟩;cases h
  | some n =>
    constructor
    · rintro ⟨ok,e⟩; exact ⟨ok,n,rfl,of_decide_eq_true e⟩
    · rintro ⟨ok,z,h,rest⟩;cases h;exact ⟨ok,decide_eq_true rest⟩

def All (p : Program) (r : Row) := ∀ m, 1 ≤ m → m < p.stop r → Good p r m

theorem row_iff (h : p.range r) : p.rowOK r = true ↔ All p r := by
  rw [Program.rowOK,checks_iff,Nat.add_sub_of_le (Nat.le_of_lt h.2.1)]
  exact ⟨fun all i lo hi => one.mp (all i lo hi),fun all i lo hi => one.mpr (all i lo hi)⟩

theorem all_months : check p = true ↔ p.known = true ∧ Bounds p ∧ All p p.a ∧ All p p.b := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨k,b,a,c⟩ => ⟨k,b,(row_iff b.2.2.1).mp a,(row_iff b.2.2.2).mp c⟩,
    fun ⟨k,b,a,c⟩ => ⟨k,b,(row_iff b.2.2.1).mpr a,(row_iff b.2.2.2).mpr c⟩⟩

end JsProof.Test262.TemporalMonth
