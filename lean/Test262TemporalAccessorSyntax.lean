import ObjectTemporalProjectionLaws
import Test262TemporalTextRead
import Test262TemporalGetter
import Test262RealmNames

/-!
Constructor arguments and ISO input strings use different conversion paths.
Every observation in one Script concerns a single inherited accessor.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

abbrev Tokens := TemporalLex.Tokens

inductive Source where
  | construct (input : Input)
  | fromISO (f : Family) (text : Text)
  deriving Repr, Lean.ToExpr

def Source.family : Source → Family
  | .construct p => p.family
  | .fromISO f _ => f

def Source.evaluate : Source → Option Payload
  | .construct p => p.evaluate
  | .fromISO f text => (ISO.convert f text).bind fun x =>
    if x.zone = .utc then some x.payload else none

inductive Converted : Source → Payload → Prop where
  | ctor : p.Valid v → Converted (.construct p) v
  | iso : ISO.Parsed f text ⟨v,.utc⟩ → Converted (.fromISO f text) v

variable {x : Source} {v : Payload}

theorem converted (h : x.evaluate = some v) : Converted x v := by
  cases x with
  | construct p => exact .ctor (TemporalConstruct.valid h)
  | fromISO f text =>
    simp only [Source.evaluate] at h
    cases hit : ISO.convert f text with
    | none => rw [hit] at h; cases h
    | some reading =>
      obtain ⟨w,z⟩ := reading
      rw [hit] at h
      by_cases ok : z = .utc
      · cases ok
        cases h
        exact .iso (ISO.parsed hit)
      · simp only [Option.bind_some,ok,ite_false] at h
        cases h

theorem Converted.spec (c : Converted x v) : v.family = x.family ∧ v.valid = true := by
  cases c with
  | ctor h => exact h.2.2
  | iso h => exact ⟨h.brand,h.valid⟩

structure Site where
  family : Family
  field : String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Row where
  binding : Option String
  input : Source
  field : String
  expected : Scalar
  typeTest : Option Text
  deriving Repr, Lean.ToExpr

def Row.site (r : Row) : Site := ⟨r.input.family,r.field⟩

structure Program where
  first : Row
  rest : List Row
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) := p.first.site
def Program.rows (p : Program) := p.first :: p.rest

end JsProof.Test262.TemporalAccessor
