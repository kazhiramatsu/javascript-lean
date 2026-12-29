import ObjectTemporalCivilAdvance

/-!
NonISODateAdd for date durations, with subtraction normalized first.
RangeError witnesses a missing leap month or an excessive day. Unknown
provider years, unsupported fields or exhausted search yield no result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Shift
open CalendarYear CalendarMonth Balance

def perform (s : System) (k : CalendarYear.Kind) (v : DateValue) (d : Amount)
    (sub reject : Bool) : Option Answer := do
  guard (d.allowed k)
  let a := d.orient sub
  let x ← target s v a
  if reject && x.excess v then return .rangeError
  return .normal (← advance s k v a x)

inductive Outcome (s : System) (k : CalendarYear.Kind) (v : DateValue) (a : Amount) :
    Bool → Answer → Prop where
  | overflow (choice : Chosen s v a x) (reason :
      (x.plan.ordinal (sourceCode v) = none ∧ s.common (sourceCode v) = some x.code) ∨
        x.width < v.place.day) :
      Outcome s k v a true .rangeError
  | date {reject : Bool} (step : Advanced s k v a x u)
      (policy : reject = true → sourceCode v = x.code ∧ x.day v = v.place.day) :
      Outcome s k v a reject (.normal u)

structure Applied (s : System) (k : CalendarYear.Kind) (v : DateValue)
    (d : Amount) (sub reject : Bool) (out : Answer) : Prop where
  input : Valid s k v
  amount : d.allowed k
  result : Outcome s k v (d.orient sub) reject out

variable {s : System} {k : CalendarYear.Kind} {v u : DateValue} {d : Amount}
  {sub reject : Bool} {out : Answer}

theorem applied (input : Valid s k v) (ok : perform s k v d sub reject = some out) :
    Applied s k v d sub reject out := by
  unfold perform at ok
  obtain ⟨_,allowed,ok⟩ := unpack ok
  obtain ⟨x,choice,ok⟩ := unpack ok
  refine ⟨input,requireTrue allowed,?_⟩
  have h := chosen choice
  split at ok
  · next bad =>
    obtain ⟨r,b⟩ := Bool.and_eq_true_iff.mp bad
    cases ok
    subst reject
    exact .overflow h (h.reason b)
  · next good =>
    obtain ⟨_,step,ok⟩ := unpack ok
    cases ok
    refine .date (advanced h step) ?_
    intro r
    have safe : x.excess v = false :=
      Bool.eq_false_iff.mpr (fun e => good (Bool.and_eq_true_iff.mpr ⟨r,e⟩))
    exact Target.unaltered safe

theorem Applied.kept (h : Applied s k v d sub reject (.normal u)) : Valid s k u := by
  cases h.result with
  | date step _ => exact step.valid

theorem Applied.clock (h : Applied s k v d sub reject (.normal u)) :
    clockNs (u.payload k) = clockNs (v.payload k) := by
  have t := h.kept.read.2
  exact t.trans h.input.read.2.symm

theorem Applied.rejects (h : Applied s k v d sub reject .rangeError) :
    reject = true ∧ ∃ x, Chosen s v (d.orient sub) x ∧
      ((x.plan.ordinal (sourceCode v) = none ∧ s.common (sourceCode v) = some x.code) ∨
        x.width < v.place.day) := by
  cases h.result with
  | overflow choice reason => exact ⟨rfl,_,choice,reason⟩

end JsProof.Objects.Temporal.Civil.Shift
