import ObjectTemporalYearAnchor

/-!
A calendar tag is paired with the ISO payload. The model exposes the
three observations on an object at the start of a year. The year is
identified by the payload's UTC day and the tag, independently of the
input property bag that was used to create the object.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

inductive Property where
  | leap | days | months
  deriving DecidableEq, Lean.ToExpr

def Property.name : Property → String
  | .leap => "inLeapYear"
  | .days => "daysInYear"
  | .months => "monthsInYear"

inductive Answer where
  | flag (b : Bool)
  | num (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def read (c : Calendar) (y : Nat) : Property → Answer
  | .leap => .flag (c.isLeap y)
  | .days => .num (c.days y)
  | .months => .num c.pattern.months

def Calendar.common (c : Calendar) : Nat :=
  if c.pattern = .tabular then 354 else 365

def observe (c : Calendar) (y : Nat) : Property → Answer
  | .leap => .flag (decide (c.common < (c.widths y).sum))
  | .days => .num (c.epoch (y+1) - c.epoch y).toNat
  | .months => .num (c.widths y).length

theorem measured (c : Calendar) (y : Nat) (k : Property) :
    observe c y k = read c y k := by
  cases k
  · simp only [observe,read,Calendar.widths,total,Pattern.length,Calendar.common]
    cases c.isLeap y <;> simp
  · simp [observe,read,distance,Calendar.widths,total,Calendar.days]
  · rw [observe,read,Calendar.widths,count]

def Calendar.payload (c : Calendar) (k : Kind) (y : Nat) :=
  k.make (dateAt (c.epoch y))

def Calendar.valid (c : Calendar) (k : Kind) (y : Nat) : Bool :=
  c.covers y && ((dateAt (c.epoch y)).valid &&
    (decide ((dateAt (c.epoch y)).epochDays = c.epoch y) && (c.payload k y).valid))

structure Starts (c : Calendar) (k : Kind) (y : Nat) (v : Payload) : Prop where
  covers : c.covers y = true
  first : ∃ n ms, c.widths y = n :: ms ∧ 1 ≤ n
  iso : ∃ d : Date, d.valid = true ∧ d.epochDays = c.epoch y ∧ k.make d = v
  valid : v.valid = true
  kind : v.family = k.family
  localDay : dayOf v = some (c.epoch y)

variable {c : Calendar} {y : Nat} {k : Kind} {v : Payload}

theorem starts (ok : c.valid k y = true) : Starts c k y (c.payload k y) := by
  rw [Calendar.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨within,ok,exactDay,valid⟩ := ok
  exact ⟨within, first_day _ _, ⟨_,ok,exactDay,rfl⟩,valid,
    correct_family _ _, by rw [Calendar.payload,local_day,exactDay]⟩

def Observed (c : Calendar) (v : Payload) (p : Property) (a : Answer) : Prop :=
  ∃ d z, dayOf v = some d ∧ c.Contains z d ∧ a = observe c z p

theorem getter (h : Starts c k y v) (p : Property) (a : Answer) :
    Observed c v p a ↔ a = read c y p := by
  have holds : c.Contains y (c.epoch y) := ⟨Int.le_refl _,positive _ _⟩
  constructor
  · rintro ⟨d,z,day,mem,rfl⟩
    obtain rfl := Option.some.inj (day.symm.trans h.localDay)
    rw [unique mem holds,measured]
  · intro eq
    exact ⟨_,_,h.localDay,holds,eq.trans (measured _ _ _).symm⟩

end JsProof.Objects.Temporal.CalendarYear
