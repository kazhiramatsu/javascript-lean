import ObjectTemporalCivilDifferenceTail

/-!
NonISODateUntil at default precision. The final trial must be within
both the code and the ordinal boundary. The remainder has the same
direction as the original comparison, even after a shorter month.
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

def remainder (s : System) (a b : DateValue) (u : Measure) (y m : Int) : Option Amount := do
  let x ← target s a (trial y m)
  guard (!byCode a b y && !byOrdinal a b x)
  let gap := distance a b x
  guard (decide (signed (backwards a b) gap.natAbs = gap))
  return assemble (backwards a b) u y m gap.natAbs

def calculate (s : System) (a b : DateValue) (u : Measure) : Option Amount := do
  if epoch a = epoch b then return {}
  let y ← years s a b u
  let m ← months s a b u y
  remainder s a b u y m

structure Balanced (s : System) (a b : DateValue) (u : Measure) (d : Amount)
    (x : Shift.Target) : Prop where
  selected : Chosen s a (trial d.years d.months) x
  code : byCode a b d.years = false
  ordinal : byOrdinal a b x = false
  trials : Tail u (backwards a b) (distance a b x).natAbs d
  exactDay : x.slot.plan.start + x.base a + d.elapsed = epoch b

inductive Between (s : System) (a b : DateValue) (u : Measure) : Amount → Prop where
  | same (eq : epoch a = epoch b) : Between s a b u {}
  | different {d x} (ne : epoch a ≠ epoch b)
      (year : Years s a b u d.years) (month : Months s a b u d.years d.months)
      (last : Balanced s a b u d x) : Between s a b u d

variable {s : System} {a b : DateValue} {u : Measure} {y m : Int} {d : Amount}

theorem balanced (ok : remainder s a b u y m = some d) :
    d.years = y ∧ d.months = m ∧ ∃ x, Balanced s a b u d x := by
  unfold remainder at ok
  obtain ⟨x,ch,ok⟩ := Shift.unpack ok
  obtain ⟨_,stay,ok⟩ := Shift.unpack ok
  obtain ⟨_,orient,ok⟩ := Shift.unpack ok
  cases ok
  obtain ⟨code,ord⟩ := Bool.and_eq_true_iff.mp (Shift.requireTrue stay)
  refine ⟨rfl,rfl,x,Shift.chosen ch,Bool.not_eq_true' _ |>.mp code,
    Bool.not_eq_true' _ |>.mp ord,tail _ _ _ _ _,?_⟩
  rw [elapsed,of_decide_eq_true (Shift.requireTrue orient),distance,Int.add_comm,Int.sub_add_cancel]

theorem calculated (ok : calculate s a b u = some d) : Between s a b u d := by
  unfold calculate at ok
  split at ok
  · next eq => cases ok;exact .same eq
  · next ne =>
    obtain ⟨y,yr,ok⟩ := Shift.unpack ok
    obtain ⟨m,mo,rest⟩ := Shift.unpack ok
    obtain ⟨rfl,rfl,x,last⟩ := balanced rest
    exact .different ne (yearSteps yr) (monthSteps mo) last

end JsProof.Objects.Temporal.Civil.Difference
