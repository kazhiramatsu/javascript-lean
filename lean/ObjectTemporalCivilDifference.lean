import ObjectTemporalCivilDifferenceRecord

/-!
Calendar difference at exact day precision or at month precision for
year-months anchored to day one. The date-time fragment uses equal
clocks in UTC. Addition must recover the original second receiver.
Since negates the computed fields only after this check.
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

def admitted (k : CalendarYear.Kind) : Measure → Bool
  | .year | .month => true
  | .week | .day => k != .yearMonth
  | _ => false

def compute (s : System) (k : CalendarYear.Kind) (since : Bool) (a b : DateValue) (u : Measure) :
    Option Amount := do
  guard (admitted k u)
  let d ← calculate s a b u
  let .normal goal ← Shift.perform s k a d false false | none
  guard (decide (goal.place = b.place))
  let out := d.orient since
  guard (out.allowed k)
  return out

structure Result (s : System) (k : CalendarYear.Kind) (since : Bool) (a b : DateValue)
    (u : Measure) (out : Amount) : Prop where
  first : Valid s k a
  second : Valid s k b
  unit : admitted k u
  duration : out.allowed k
  derivation : ∃ d, Between s a b u d ∧ Shift.Applied s k a d false false (.normal b) ∧
    out = d.orient since

variable {s : System} {k : CalendarYear.Kind} {since : Bool} {a b goal : DateValue} {u : Measure}
    {out d : Amount}

theorem samePlace (ha : Valid s k a) (hb : Valid s k b) (eq : a.place = b.place) : a = b := by
  have pa := ha.provider
  rw [eq] at pa
  have hit := Option.some.inj (pa.symm.trans hb.provider)
  cases a
  cases b
  cases eq
  cases hit
  rfl

theorem computed (v : Valid s k a) (w : Valid s k b)
    (ok : compute s k since a b u = some out) : Result s k since a b u out := by
  unfold compute at ok
  obtain ⟨_,admit,ok⟩ := Shift.unpack ok
  obtain ⟨raw,worked,ok⟩ := Shift.unpack ok
  obtain ⟨response,shift,ok⟩ := Shift.unpack ok
  cases response with
  | rangeError => contradiction
  | normal last =>
    obtain ⟨_,eq,ok⟩ := Shift.unpack ok
    obtain ⟨_,allowed,ok⟩ := Shift.unpack ok
    cases ok
    have applied := Shift.applied v shift
    have same := samePlace applied.kept w (of_decide_eq_true (Shift.requireTrue eq))
    subst last
    exact ⟨v,w,Shift.requireTrue admit,Shift.requireTrue allowed,raw,calculated worked,applied,rfl⟩

theorem Result.recovers (h : Result s k since a b u out) :
    Shift.Applied s k a out since false (.normal b) := by
  obtain ⟨raw,_,step,rfl⟩ := h.derivation
  refine ⟨h.first,h.duration,?_⟩
  have e : (raw.orient since).orient since = raw.orient false := by
    cases since
    · rfl
    · exact raw.inverse
  rw [e]
  exact step.result

end JsProof.Objects.Temporal.Civil.Difference
