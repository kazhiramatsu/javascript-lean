import ObjectTemporalCivilDifferenceCross

/-!
The first position records the year and the chosen month code. A
successful step reads the width at the new position and gives a full
Chosen derivation for a trial from the original date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)
open Balance (Slot Moved Axis adjacent)

def seed (s : System) (a : DateValue) (y : Int) : Option Shift.Target := do
  let z ← s.plan (a.place.year + y)
  let code ← z.choose s (sourceCode a)
  let m ← z.ordinal code
  return ⟨z,code,m,⟨a.place.year + y,z,↑m - 1⟩,0⟩

structure Position (s : System) (back : Bool) (a : DateValue) (y m : Int) (x : Shift.Target) : Prop where
  year : s.plan (a.place.year + y) = some x.plan
  choice : x.plan.choose s (sourceCode a) = some x.code
  ordinal : x.plan.ordinal x.code = some x.month
  current : s.plan x.slot.year = some x.slot.plan
  future : Future s back (a.place.year + y) (↑x.month - 1 + m) x.slot

def following (s : System) (back : Bool) (x : Shift.Target) : Option Shift.Target := do
  let t ← cross s back x.slot.year x.slot.plan (next back x.slot.index)
  guard (decide (0 ≤ t.index ∧ t.index < Axis.months.span t.plan))
  let w ← CalendarMonth.width t.plan.widths t.index.toNat
  guard (decide (0 < w))
  return { x with slot := t, width := w }

variable {s : System} {a : DateValue} {back : Bool} {y m : Int} {x r : Shift.Target}

theorem initial (ok : seed s a y = some x) : Position s back a y 0 x := by
  unfold seed at ok
  obtain ⟨z,p,ok⟩ := Shift.unpack ok
  obtain ⟨c,choice,ok⟩ := Shift.unpack ok
  obtain ⟨n,ord,ok⟩ := Shift.unpack ok
  cases ok
  refine ⟨p,choice,ord,p,?_⟩
  rw [Int.add_zero]
  exact sameYear s back (a.place.year + y) (↑n - 1) z

theorem nextAdd (back : Bool) (i j : Int) : next back (i+j) = i + next back j := by
  cases back
  · exact Int.add_assoc i j 1
  · exact Int.add_sub_assoc i j 1

theorem progress (pos : Position s back a y m x) (ok : following s back x = some r) :
    Position s back a y (next back m) r ∧ Chosen s a (trial y (next back m)) r := by
  unfold following at ok
  obtain ⟨t,step,ok⟩ := Shift.unpack ok
  obtain ⟨_,range,ok⟩ := Shift.unpack ok
  obtain ⟨w,measured,ok⟩ := Shift.unpack ok
  obtain ⟨_,ne,ok⟩ := Shift.unpack ok
  cases ok
  obtain ⟨p,f⟩ := crossed pos.current step
  have chain := pos.future.advance f
  rw [nextAdd] at chain
  have bounds := of_decide_eq_true (Shift.requireTrue range)
  have motion : Moved s .months t.year (offset back t.index 0) t := by
    rw [zero]
    exact .inside p bounds.1 bounds.2
  have reach := chain 0 motion
  rw [zero] at reach
  exact ⟨⟨pos.year,pos.choice,pos.ordinal,p,chain⟩,
    ⟨pos.year,pos.choice,pos.ordinal,reach,measured,of_decide_eq_true (Shift.requireTrue ne)⟩⟩

end JsProof.Objects.Temporal.Civil.Difference
