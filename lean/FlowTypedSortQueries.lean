import ObjectTypedSortSchedule
import FlowClassEvents
import FlowLinear

/-! Every finite comparison schedule emits one result per query.
Missing primitive keys delegate to a caller-supplied effectful plan.
Splits retain the state where the first part stopped. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TypedSortQueries
open Objects.TypedArrays.Order (Query Access)
open Objects.ArraySort (Keyer)
open Linear (Code effect sequence expansion)
variable {S : Type} {fallback : Access S} {user : Query → Code S Bool}
  {key : Keyer} {s t : S} {qs more : List Query} {results : List Bool}

def Implements (user : Query → Code S Bool) (fallback : Access S) :=
  ∀ h q, effect (user q) h = fallback h q

def step (key : Keyer) (user : Query → Code S Bool) (q : Query) : Code S Bool :=
  match key q.1,key q.2 with
  | some x,some y => .done (Objects.ArraySort.le x y)
  | _,_ => user q

theorem step_effect (ok : Implements user fallback) (key : Keyer) (q : Query) (s : S) :
    effect (step key user q) s = Objects.TypedArrays.Order.check key fallback s q := by
  rw [step,Objects.TypedArrays.Order.check]
  cases key q.1 <;> cases key q.2 <;> first | exact ok s q | rfl

def run (key : Keyer) (user : Query → Code S Bool) := Events.compile (step key user)

theorem run_effect (ok : Implements user fallback) (key : Keyer) (qs : List Query) (s : S) :
    effect (run key user qs) s = Objects.TypedArrays.Order.compareAll key fallback s qs := by
  unfold run
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [Events.compile,sequence,step_effect ok,Objects.TypedArrays.Order.compareAll]
    cases fallbackHead : Objects.TypedArrays.Order.check key fallback s q with
    | none => rfl
    | some pair =>
      rcases pair with ⟨answer,h⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases Objects.TypedArrays.Order.compareAll key fallback h qs with
      | none => rfl
      | some pair => cases pair; rfl

def Trace (key : Keyer) (user : Query → Code S Bool) (qs : List Query)
    (s : S) (results : List Bool) (t : S) :=
  VM.Trace expansion (VM.start (run key user qs) s) (VM.start (.done results) t)

theorem trace_iff (ok : Implements user fallback) :
    Trace key user qs s results t ↔
    Objects.TypedArrays.Order.compareAll key fallback s qs = some (results,t) := by
  rw [Trace,Linear.trace_iff,run_effect ok]

theorem append :
    Trace key user (qs ++ more) s results t ↔ ∃ first mid last,
    Trace key user qs s first mid ∧ Trace key user more mid last t ∧ results = first ++ last :=
  Events.trace_append

end JsProof.Flow.TypedSortQueries
