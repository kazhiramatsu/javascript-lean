import ObjectTemporalCalendarRenderStyle
import Test262TemporalCalendarInputDefault
import Test262TemporalStringPrecisionCall
import Test262TemporalJsonRenderCall

/-!
Preserve the calendar as a separate internal slot. Constructors
interpret the preceding fields as ISO even on a non-ISO receiver.
Options are resolved from the same ordered property reads used for
precision. JSON ignores a supplied argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

inductive Plan where
  | json | ignored | showName (arg : Option Text)
  deriving Lean.ToExpr

def Plan.method : Plan → Method
  | .showName .. => .display
  | _ => .json

def Plan.bag (arg : Option Text) : Bag :=
  .literal [(.calendarName,(arg.map text).getD .undef)]

def choose (f : Family) (b : Bag) : Option Show := do
  let order ← Options.readOrder .display f
  let _ ← settings f b
  let value := TemporalStringPrecision.read b order .calendarName
  option (TemporalStringPrecision.text value)

def Plan.mode (f : Family) : Plan → Option Show
  | .showName arg => choose f (bag arg)
  | _ => some .auto

def suffix : Name → List Literal
  | .iso => []
  | .gregorian => [.text Name.gregorian.id]

structure Row where
  calendar : Name
  expected : Text
  description : Option Text
  deriving Lean.ToExpr

def Row.values (j : ObjectId) (x : Row) : List V :=
  [.object j,text x.expected] ++ x.description.toList.map text

structure Program where
  family : Family
  left : List Literal
  receiver : String
  plan : Plan
  first : Row
  second : Option Row
  deriving Lean.ToExpr

abbrev Slots := ObjectId → Option Name
def attach (c : Slots) (i : ObjectId) (n : Name) : Slots := fun j => if j = i then some n else c j

def Row.correct (v : Payload) (s : Show) (x : Row) : Bool :=
  decide (display x.calendar s v = some x.expected)

def check (p : Program) :=
  decide (calendarIndex p.family = some p.left.length) &&
  (Input.mk p.family p.left).evaluate.any fun v =>
    (p.plan.mode p.family).any fun s =>
      p.first.correct v s && p.second.all (Row.correct v s)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {h : CalendarId.Host}
  {i j fn : ObjectId} {x y : Row} {p : Program} {v : Payload} {s : Show} {q : Plan}
  {l : List Literal} {n : Name} {b : Bag} {a : ObjectId} {c : Slots}

structure Checked (p : Program) (v : Payload) (s : Show) : Prop where
  position : calendarIndex p.family = some p.left.length
  source : (Input.mk p.family p.left).Valid v
  mode : p.plan.mode p.family = some s
  first : display p.first.calendar s v = some p.first.expected
  second : ∀ y, p.second = some y → display y.calendar s v = some y.expected

theorem checked (ok : check p = true) : ∃ v s, Checked p v s := by
  obtain ⟨pos,h⟩ := Bool.and_eq_true_iff.mp ok
  cases made : (Input.mk p.family p.left).evaluate with
  | none => rw [made] at h; cases h
  | some v =>
    rw [made] at h
    change (p.plan.mode p.family).any _ = true at h
    cases selected : p.plan.mode p.family with
    | none => rw [selected] at h; cases h
    | some s =>
      rw [selected] at h
      obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨v,s,of_decide_eq_true pos,TemporalConstruct.valid made,selected,of_decide_eq_true one,?_⟩
      intro y hy
      rw [hy] at two
      exact of_decide_eq_true two

end JsProof.Test262.TemporalCalendarRender
