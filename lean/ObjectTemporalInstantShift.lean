import ObjectTemporalRenderISO
import ObjectAssignPlan

/-! Stage 4 Temporal §§8.5.5, 8.5.10. The admitted duration has
only a nanosecond component. The exact mathematical displacement is
checked against the inclusive instant interval before allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.InstantShift
open Values (Text)

def duration (n : Int) : Duration := {nanoseconds:=n}

theorem normalized (n : Int) : (duration n).normalized = n := by
  change (0 : Int) + n = n
  exact Int.zero_add n

def displacement (subtract : Bool) (amount : Int) :=
  if subtract then -amount else amount

def result (start : Int) (subtract : Bool) (amount : Int) :=
  start + displacement subtract amount

inductive Completion where
  | instant (ns : Int)
  | rangeError
  deriving DecidableEq, Lean.ToExpr

def run (start : Int) (subtract : Bool) (amount : Int) : Completion :=
  if validInstant (result start subtract amount) then .instant (result start subtract amount) else .rangeError

inductive Steps (start : Int) (subtract : Bool) (amount : Int) : Completion → Prop where
  | success : ns = start + (duration (displacement subtract amount)).normalized →
      validInstant ns = true → Steps start subtract amount (.instant ns)
  | overflow : ns = start + (duration (displacement subtract amount)).normalized →
      validInstant ns = false → Steps start subtract amount .rangeError

theorem run_iff {n sub a v} : run n sub a = v ↔ Steps n sub a v := by
  constructor
  · rintro rfl
    have eq : result n sub a = n + (duration (displacement sub a)).normalized := by
      rw [normalized];rfl
    cases inside : validInstant (result n sub a) with
    | true => rw [run,inside]; exact .success eq inside
    | false => rw [run,inside]; exact .overflow eq inside
  · intro step
    cases step with
    | success eq ok | overflow eq ok =>
      rw [normalized] at eq
      cases eq
      rw [run,result,ok]
      rfl

theorem unique {n sub a v z} (x : Steps n sub a v) (y : Steps n sub a z) : v = z :=
  (run_iff.mpr x).symm.trans (run_iff.mpr y)

theorem range_iff (n : Int) (sub : Bool) (a : Int) :
    run n sub a = .rangeError ↔ ¬ (-limit ≤ result n sub a ∧ result n sub a ≤ limit) := by
  rw [run,validInstant]
  split
  · next yes => exact ⟨(by intro bad;cases bad),fun no => False.elim (no (of_decide_eq_true yes))⟩
  · next no => exact ⟨fun _ h => no (decide_eq_true h),fun _ => rfl⟩

def rendering (n : Int) : Option Text := do
  let s ← Render.encode .auto (.zonedUTC n)
  guard (Render.checkISO .auto (.zonedUTC n) s)
  return s

structure Rendered (n : Int) (s : Text) : Prop where
  encoded : Render.Encoded .auto (.zonedUTC n) s
  utc : ∃ c, Rounding.utc n = some c ∧ c.epoch = n ∧
    s = Render.combined .auto c ++ Options.ascii "+00:00[UTC]"

theorem rendered {n s} (ok : rendering n = some s) : Rendered n s := by
  unfold rendering at ok
  obtain ⟨text,enc,h⟩ := Assign.bind_some_iff.mp ok
  cases valid : Render.checkISO .auto (.zonedUTC n) text with
  | false => rw [valid] at h; cases h
  | true =>
    rw [valid] at h
    cases h
    refine ⟨Render.checkedISO valid,?_⟩
    unfold Render.encode at enc
    obtain ⟨c,when,spelled⟩ := Assign.map_some enc
    exact ⟨c,when,(Rounding.utc_exact when).2,spelled.symm⟩

end JsProof.Objects.Temporal.InstantShift
