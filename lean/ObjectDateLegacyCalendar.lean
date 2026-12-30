import ObjectDateRead
import ObjectDateNumericWrite

/-! ECMA-262 (2025) B.2.3.1–2, with local time equal to UTC.
Coercion produces an integral part after rounding to Number. Both
non-finite outcomes lead to an invalid date on the setter path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.Dates.LegacyYear

def offset : Epoch → Epoch
  | .finite n => .finite (n - 1900)
  | .invalid => .invalid

def getYear (e : Epoch) : Option Epoch := do
  let y ← readUTC (.get false .fullYear) e
  if y.safe && (offset y).safe then some (offset y) else none

theorem read {e out} (ok : getYear e = some out) :
    ∃ y, ReadUTC (.get false .fullYear) e y ∧ y.safe = true ∧
      (offset y).safe = true ∧ out = offset y := by
  cases year : readUTC (.get false .fullYear) e with
  | none => rw [getYear,year] at ok; cases ok
  | some y =>
    rw [getYear,year] at ok
    change (if y.safe && (offset y).safe then some (offset y) else none) = some out at ok
    split at ok
    next h => cases ok; exact ⟨_,read_sound year,(Bool.and_eq_true_iff.mp h).1,
      (Bool.and_eq_true_iff.mp h).2,rfl⟩
    next => cases ok

def referenceTime : Epoch → Int
  | .invalid => 0
  | .finite n => n

def expanded : Epoch → Epoch
  | .invalid => .invalid
  | .finite n => .finite (fullYear n)

def replace (p : Parts) : Epoch → Option Epoch
  | .invalid => some .invalid
  | .finite n => ({p with year := fullYear n} : Parts).make

def setYear (e year : Epoch) : Option Epoch :=
  (decompose (referenceTime e)).bind (fun p => replace p year)

inductive Calendar (e : Epoch) : Epoch → Epoch → Prop where
  | invalid : decompose (referenceTime e) = some p → Calendar e .invalid .invalid
  | year {n : Int} {p q : Parts} :
      decompose (referenceTime e) = some p → q = {p with year := fullYear n} →
      q.within = true → exact (q.makeDay * dayMs) = true →
      exact (q.makeDay * dayMs + q.makeTime) = true →
      Calendar e (.finite n) (Epoch.clip (q.makeDay * dayMs + q.makeTime))

theorem calendar {e y out} (ok : setYear e y = some out) :
    Calendar e y out ∧ out.Valid := by
  cases base : decompose (referenceTime e) with
  | none => rw [setYear,base] at ok; cases ok
  | some p =>
    rw [setYear,base] at ok
    change replace p y = some out at ok
    cases y with
    | invalid => cases ok; exact ⟨.invalid base,trivial⟩
    | finite n =>
      obtain ⟨a,b,c,d,v⟩ := Parts.made (p := {p with year := fullYear n}) ok
      rw [d]
      exact ⟨.year base rfl a b c,Epoch.clipped _⟩

theorem as_edit {e y out} (ok : setYear e y = some out) :
    edit (.set false .fullYear) e [expanded y] = some (.store out) := by
  have change_eq : edit (.set false .fullYear) e [expanded y] =
      change .fullYear (referenceTime e) [expanded y] := by cases e <;> rfl
  rw [change_eq]
  cases base : decompose (referenceTime e) with
  | none => rw [setYear,base] at ok;cases ok
  | some p =>
    rw [setYear,base] at ok
    unfold change
    rw [base]
    cases y with
    | invalid => cases ok;rfl
    | finite n =>
      change ({p with year := fullYear n} : Parts).make = some out at ok
      change (({p with year := fullYear n} : Parts).make.bind (fun x => some (Edit.store x))) = _
      rw [ok];rfl

end JsProof.Objects.Dates.LegacyYear
