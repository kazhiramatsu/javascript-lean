import ObjectTemporalStepRoundDuration
import Test262TemporalIncrement
import Test262TemporalRoundUnits

/-!
Each option literal retains its insertion order. A present undefined
property and an absent property resolve the same way only after an
ordinary property read. Decimal input first becomes a binary64 value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)

/-- Absent, own undefined, and a numeric expression are separate
inputs even when they lead to the same chosen increment. -/
inductive InputField (α : Type) where
  | absent
  | undef
  | literal (x : α)
  deriving Lean.ToExpr

def InputField.push (f : InputField α) (k : Field) (v : V) (xs : Entries) : Entries :=
  match f with
  | .absent => xs
  | .undef => (k,.undef)::xs
  | .literal _ => (k,v)::xs

def amount : InputField TemporalIncrement.Expr → Option (Option Number)
  | .absent | .undef => some none
  | .literal e => e.eval.map some

def mode : InputField Text → Option Text
  | .absent | .undef => none
  | .literal s => some s

structure Args where
  name : Text
  increment : InputField TemporalIncrement.Expr
  rounding : InputField Text
  deriving Lean.ToExpr

def number : Option Number → V
  | some x => .primitive (.number x)
  | none => .undef

def text : Option Text → V
  | some x => .primitive (.text x)
  | none => .undef

def Args.bag (a : Args) (n : Option Number) : Bag :=
  let xs : Entries := [(.smallestUnit,.primitive (.text a.name))]
  let xs := a.increment.push .roundingIncrement (number n) xs
  .literal (a.rounding.push .roundingMode (text (mode a.rounding)) xs)

def Args.settings (a : Args) (n : Option Number) : StepRound.Fields :=
  ⟨a.name,n,mode a.rounding⟩

inductive Numeric : InputField TemporalIncrement.Expr → Option Number → Prop where
  | absent : Numeric .absent none
  | undef : Numeric .undef none
  | literal : TemporalIncrement.ValueOf e v → Numeric (.literal e) (some v)

theorem numeric {a n} (ok : amount a = some n) : Numeric a n := by
  cases a with
  | absent => cases ok; exact .absent
  | undef => cases ok; exact .undef
  | literal e =>
    cases h : e.eval with
    | none => rw [amount,h] at ok; cases ok
    | some v =>
      rw [amount,h] at ok
      cases ok
      exact .literal (TemporalIncrement.eval_iff.mp h)

structure Extracts (a : Args) (n : Option Number) : Prop where
  numeric : Numeric a.increment n
  absentLargest : (a.bag n).lookup .largestUnit = .undef
  absentRelative : (a.bag n).lookup .relativeTo = .undef
  increment : (a.bag n).lookup .roundingIncrement = number n
  rounding : (a.bag n).lookup .roundingMode = text (mode a.rounding)
  smallest : (a.bag n).lookup .smallestUnit = .primitive (.text a.name)

theorem extracts {a : Args} {n} (ok : amount a.increment = some n) : Extracts a n := by
  have inc := numeric ok
  refine ⟨inc,?_,?_,?_,?_,?_⟩ <;>
    obtain ⟨name,i,m⟩ := a <;> cases m <;> cases inc <;> rfl

end JsProof.Test262.TemporalStepRound
