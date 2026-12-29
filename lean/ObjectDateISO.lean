import ObjectDateCalendar
import ObjectAssignPlan
import ObjectTemporalRenderISO

/-!
ECMA-262 §21.4.4.36. Validate the receiver before interpreting its
[[DateValue]]. A non-Date and an invalid Date throw distinct errors.
For each successful result the inverse ISO grammar must recover the
exact UTC instant, including the three millisecond digits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Dates.ISO
open Temporal.Rounding (Civil utc utc_exact)
open Temporal.Render (checkISO checkedISO combined)
open Values (Text)

inductive Result where
  | typeError
  | rangeError
  | normal (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def width (year : Int) : Nat := if 0 ≤ year ∧ year ≤ 9999 then 24 else 27

def spell (c : Civil) := combined .milli c ++ [90]

def format (ms : Int) : Option Result := do
  let c ← utc (ms * 1000000)
  if c.date.year.natAbs > 999999 then return .rangeError
  let s := spell c
  guard (decide (c.time.microsecond = 0 ∧ c.time.nanosecond = 0 ∧
    s.length = width c.date.year) && checkISO .milli (.instant (ms * 1000000)) s)
  return .normal s

structure Written (ms : Int) (s : Text) (c : Civil) : Prop where
  calendar : c.date.dateTime c.time = true
  epoch : c.epoch = ms * 1000000
  precise : c.time.microsecond = 0 ∧ c.time.nanosecond = 0
  year : c.date.year.natAbs ≤ 999999
  text : s = spell c
  length : s.length = width c.date.year
  inverse : Temporal.Render.Encoded .milli (.instant (ms * 1000000)) s

inductive Formatted (ms : Int) : Result → Prop where
  | extended : utc (ms * 1000000) = some c → c.date.year.natAbs > 999999 →
      Formatted ms .rangeError
  | success : Written ms s c → Formatted ms (.normal s)

theorem formatted {ms out} (ok : format ms = some out) : Formatted ms out := by
  unfold format at ok
  obtain ⟨c,selected,rest⟩ := Assign.bind_some_iff.mp ok
  by_cases outside : c.date.year.natAbs > 999999
  · rw [ite_eq_left outside] at rest
    cases rest
    exact .extended selected outside
  · rw [ite_eq_right outside] at rest
    let s := spell c
    cases test : decide (c.time.microsecond = 0 ∧ c.time.nanosecond = 0 ∧
        s.length = width c.date.year) && checkISO .milli (.instant (ms * 1000000)) s with
    | false =>
      dsimp only at rest
      unfold s at test
      rw [test] at rest
      cases rest
    | true =>
      dsimp only at rest
      unfold s at test
      rw [test] at rest
      cases rest
      rw [Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨valid,epoch⟩ := utc_exact selected
      exact .success ⟨valid,epoch,⟨test.1.1,test.1.2.1⟩,Nat.le_of_not_gt outside,rfl,
        test.1.2.2,checkedISO test.2⟩

theorem suffix {ms s c} (w : Written ms s c) :
    s = combined .milli c ++ [90] ∧ (s.length = 24 ∨ s.length = 27) := by
  refine ⟨w.text,?_⟩
  rw [w.length,width]
  split
  · left; rfl
  · right; rfl

def render : Epoch → Option Result
  | .invalid => some .rangeError
  | .finite ms => format ms

def run (w : World S) (v : Value) : Option Result :=
  match w.slot v with
  | none => some .typeError
  | some (_,x) => render x

inductive Steps (w : World S) (v : Value) : Result → Prop where
  | missing : w.slot v = none → Steps w v .typeError
  | invalid : w.slot v = some (i,.invalid) → Steps w v .rangeError
  | finite : w.slot v = some (i,.finite ms) → Formatted ms result → Steps w v result

theorem sound {w : World S} {v result} (ok : run w v = some result) : Steps w v result := by
  unfold run at ok
  cases hit : w.slot v with
  | none => rw [hit] at ok; cases ok; exact .missing hit
  | some row =>
    obtain ⟨i,e⟩ := row
    rw [hit] at ok
    cases e with
    | invalid => cases ok; exact .invalid hit
    | finite => exact .finite hit (formatted ok)

theorem type_iff {w : World S} {v} : run w v = some .typeError ↔ w.slot v = none := by
  constructor
  · intro ok
    cases sound ok with
    | missing absent => exact absent
    | finite _ bad => cases bad
  · intro empty; rw [run,empty]

theorem present {w : World S} {i x} (slot : w.internal i = some x) :
    run w (.object i) = render x := by rw [run,World.slot,slot]; rfl

end JsProof.Objects.Dates.ISO
