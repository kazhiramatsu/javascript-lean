import Test262TemporalDurationString

/-!
Duration objects enter the internal-slot branch of ToTemporalDuration.
This grammar distinguishes copying from a call on another receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperand
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalDurationString (Make Stored Ambient Expect Observed Converted allocate make_duration agree observed)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {strict helper : Bool}

inductive Action where
  | copy
  | shift (input : Input) (sub : Bool)
  deriving Lean.ToExpr

def Action.site : Action → Site
  | .copy => ⟨.duration,.fromString⟩
  | .shift v sub => ⟨v.family,if sub then .subtract else .add⟩

structure Program where
  call : Action
  arg : Input
  expected : Expect
  identityCheck : Bool
  deriving Lean.ToExpr

def value (arg : Input) : Option Duration := do
  let .duration d ← arg.evaluate | none
  return d

theorem duration {arg : Input} (ok : value arg = some d) :
    arg.evaluate = some (.duration d) ∧ arg.Valid (.duration d) := by
  unfold value at ok
  cases h : arg.evaluate with
  | none => rw [h] at ok; cases ok
  | some v =>
    rw [h] at ok
    cases v <;> try cases ok
    exact ⟨rfl,TemporalConstruct.valid h⟩

def passes (expected : Expect) (d : Duration) : Action → Bool
  | .copy => agree (.object (.duration d)) expected
  | .shift input sub =>
    input.evaluate.any fun x => (DurationTime.shift x sub d).any fun y =>
      agree (.object y) expected

def check (helper : Bool) (p : Program) : Bool :=
  p.call.site.target.admitted && decide (p.expected.helper = helper) &&
    (value p.arg).any fun d => passes p.expected d p.call

theorem disjoint (h : Stored r w i x) (made : Make r w y j t) : i ≠ j := by
  intro same
  have missing := made.created.2.1
  rw [← same,h.node] at missing
  cases missing

/-- A copy is a new duration with exactly the same ten slots. -/
structure Copy (r : Realm) (w : World S) (d : Duration) (i j : ObjectId)
    (t : World S) : Prop where
  input : Stored r w i (.duration d)
  conversion : Converted r (.object i) d w j t
  result : Stored r t j (.duration d)
  unchanged : Stored r t i (.duration d)
  distinct : i ≠ j
  growth : w.extendsHeap t

theorem copied (input : Stored r w i (.duration d)) : ∃ j t, Copy r w d i j t := by
  obtain ⟨j,t,made,seen,ext⟩ := make_duration r w input.valid
  exact ⟨j,t,input,.copy rfl input made,seen,input.keep ext,disjoint input made,ext⟩

end JsProof.Test262.TemporalDurationOperand
