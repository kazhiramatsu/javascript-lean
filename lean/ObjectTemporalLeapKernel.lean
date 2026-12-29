import ObjectTemporalZoneParse
import ObjectTemporalObservation

/-!
ISO 8601 leap seconds and the overflow option on numeric fields. The outer option
marks unsupported syntax. Only the inner none establishes a RangeError.
The six-field object contains ordinary data properties and no methods.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Leap
open Values (Number Text)

structure Bag where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving Lean.ToExpr, Repr

def Bag.date (b : Bag) : Date := ⟨b.year,b.month,b.day⟩

def Bag.clock (b : Bag) : Time :=
  {hour := b.hour, minute := b.minute, second := min b.second 59}

def Bag.parts (b : Bag) := [b.year,b.month,b.day,b.hour,b.minute,b.second]

def Bag.admitted (b : Bag) :=
  b.parts.all (fun n => decide (n ≤ 2^53)) && b.date.date &&
  decide (b.hour < 24 ∧ b.minute < 60)

def clockFields : Family → Bool
  | .time | .dateTime => true
  | _ => false

def data (b : Bag) : Family → Option Payload
  | .time => some (.time b.clock)
  | .dateTime => some (.dateTime b.date b.clock)
  | .date => some (.date b.date)
  | .yearMonth => some (.yearMonth {b.date with day := 1})
  | .monthDay => some (.monthDay {b.date with year := 1972})
  | _ => none

def overflow (b : Bag) (f : Family) (reject : Bool) :=
  clockFields f && reject && decide (60 ≤ b.second)

def project (b : Bag) (f : Family) (reject : Bool) : Option (Option ISO.Reading) :=
  if b.admitted then
    if overflow b f reject then some none
    else match data b f with
      | none => none
      | some x => if x.valid then some (some ⟨x,.utc⟩) else none
  else none

theorem every {α : Type} {xs : List α} {test : α → Bool} (ok : xs.all test = true) :
    ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil => intro x h; cases h
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro y mem
    cases mem with
    | head => exact first
    | tail _ h => exact ih rest _ h

theorem exact_numbers {b : Bag} (ok : b.admitted = true) :
    ∀ n ∈ b.parts, (Number.ofInt n).finiteUnits = some (false,n*2^1074) := by
  unfold Bag.admitted at ok
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro n mem
  have bound : n ≤ 2^53 := of_decide_eq_true (every a n mem)
  have sign : decide ((n : Int) < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))
  have h := Number.int_exact (z := (n : Int)) bound
  rw [sign] at h
  exact h

theorem ignores_clock {f : Family} (unread : clockFields f = false)
    (b : Bag) (reject : Bool) :
    overflow b f reject = false ∧ data b f = data {b with hour := 0, minute := 0, second := 0} f := by
  constructor
  · rw [overflow,unread]; rfl
  · cases f <;> first | rfl | cases unread

theorem overflow_iff {b : Bag} {f : Family} {reject : Bool} :
    project b f reject = some none ↔ b.admitted = true ∧ clockFields f = true ∧
      reject = true ∧ 60 ≤ b.second := by
  simp only [project,overflow,Bool.and_eq_true,decide_eq_true_eq]
  split
  · split
    · simp_all [and_assoc]
    next h =>
      simp only [and_assoc] at h
      simp only [h, and_false]
      split
      · simp
      · split <;> simp
  · simp_all

theorem constrained (b : Bag) (h : 60 ≤ b.second) :
    b.clock.second = 59 := Nat.min_eq_right (Nat.le_trans (by decide : 59 ≤ 60) h)

theorem parsed_leap (h m : Nat) :
    ISO.second true h m [54,48] = some (ISO.timeOf h m 59 0,[]) ∧
    ISO.second false h m [54,48] = none := by constructor <;> rfl

inductive Source where
  | text (s : Text)
  | fields (b : Bag)
  deriving Lean.ToExpr, Repr

def invalidZone (s : Text) :=
  match ZoneString.parts s with
  | some (_,some key) => decide (ZoneString.seconds key = some ())
  | _ => false

def convert (f : Family) (reject : Bool) : Source → Option (Option ISO.Reading)
  | .fields b => project b f reject
  | .text s =>
    if f = .zonedDateTime ∧ invalidZone s = true then some none
    else (ISO.convert f s).map some

theorem text_options (f : Family) (s : Text) :
    convert f true (.text s) = convert f false (.text s) := rfl

end JsProof.Objects.Temporal.Leap
