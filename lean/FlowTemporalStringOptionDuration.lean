import FlowTemporalStringOptionOperators

/-!
Determine the duration components returned by period rounding and
by either form of a difference. Calendar-sized differences and rounded
time increments use distinct algorithms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open TemporalConstruct (Literal)
variable {xs : List Literal} {field : Field} {since : Bool}

def rounded (field : Field) (m : Mode) (u : Text) (a : Point) : Option Duration := do
  let d ← TemporalStringOption.duration a
  let unit ← Options.unitName u
  Render.roundTime (decide (field = .largestUnit)) m
    (if field = .largestUnit then .nanosecond else unit) d

theorem rounded_of (ok : period field m u a xs = true) :
    ∃ d, rounded field m u a = some d ∧ Period field m u a xs d ∧ d.valid = true := by
  unfold period at ok
  cases input : TemporalStringOption.duration a <;> rw [input] at ok
  · cases ok
  rename_i d
  cases unit : Options.unitName u <;> rw [unit] at ok
  · cases ok
  rename_i k
  simp only [Option.any_some] at ok
  obtain ⟨choice,eq⟩ := Bool.and_eq_true_iff.mp ok
  cases got : Render.roundTime (decide (field = .largestUnit)) m
      (if field = .largestUnit then .nanosecond else k) d <;> rw [got] at eq
  · cases eq
  have good := Render.rounded got
  refine ⟨_,?_,⟨⟨d,k,payload input,unit,?_,good⟩,TemporalHelpers.matches_check eq⟩,good.valid⟩
  · rw [rounded,input,unit]
    exact got
  · intro largest
    rw [largest] at choice
    exact of_decide_eq_true choice

def difference (field : Field) (since : Bool) (m : Mode) (a b : Point) (u : Text) :=
  if field = .largestUnit then largest since a b u else TemporalDelta.evaluate since false m a b u

theorem difference_of (good : b.payload.valid = true)
    (ok : delta field since m a b u xs = true) :
    ∃ d, difference field since m a b u = some d ∧ Difference field since m a b u xs d := by
  unfold delta at ok
  by_cases top : field = .largestUnit
  · rw [ite_eq_left top] at ok
    obtain ⟨settings,out⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,mode⟩ := of_decide_eq_true settings
    cases eq : largest since a b u with
    | none => rw [eq] at out; cases out
    | some d =>
      rw [eq] at out
      refine ⟨d,by rw [difference,ite_eq_left top,eq],?_⟩
      unfold largest at eq
      obtain ⟨unit,read,compute⟩ := Exact.next eq
      exact .full top len mode read (Exact.computed compute) (TemporalHelpers.matches_check out)
  · rw [ite_eq_right top] at ok
    obtain ⟨d,proof⟩ := TemporalDelta.correct ok
    exact ⟨d,by rw [difference,ite_eq_right top]
                exact (TemporalDeltaComposition.evaluate_iff good).mpr ⟨proof.options,proof.semantics⟩,
      .rounded top proof⟩

end JsProof.Test262.TemporalStringOptionComposition
