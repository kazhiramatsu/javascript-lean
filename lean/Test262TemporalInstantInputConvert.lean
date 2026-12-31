import Test262BigIntConversionCast
import Test262TemporalAccessor
import ObjectTemporalProjectionLaws
import ObjectTemporalTargetInstance

/-!
Temporal.Instant and fromEpochNanoseconds use ToBigInt. Only fromEpochMilliseconds uses ToNumber followed by NumberToBigInt. The scale factor is applied to a mathematical integer after the binary64 divisibility check. Unsupported coercions have no result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)

inductive Entry where
  | ctor | nanos | millis
  deriving DecidableEq, Lean.ToExpr

inductive Fault where
  | type | syntax | range
  deriving DecidableEq, Lean.ToExpr

inductive Outcome where
  | created (ns : Int)
  | abrupt (why : Fault)
  deriving DecidableEq, Lean.ToExpr

def validate (z : Int) : Outcome :=
  if validInstant z then .created z else .abrupt .range

inductive Validated : Int → Outcome → Prop where
  | inside : validInstant z = true → Validated z (.created z)
  | outside : validInstant z = false → Validated z (.abrupt .range)

theorem validated (z : Int) : Validated z (validate z) := by
  unfold validate
  cases h : validInstant z
  · exact .outside h
  · exact .inside h

def nanos (x : V) : Option Outcome := do
  match ← BigIntConversion.toBigInt x with
  | .typeError => return .abrupt .type
  | .syntaxError => return .abrupt .syntax
  | .value z => return validate z
  | _ => none

inductive Nanos (x : V) : Outcome → Prop where
  | type : BigIntConversion.Converted x .typeError → Nanos x (.abrupt .type)
  | syntax : BigIntConversion.Converted x .syntaxError → Nanos x (.abrupt .syntax)
  | value : BigIntConversion.Converted x (.value n) → Validated n y → Nanos x y

theorem nanos_sound {x y} (h : nanos x = some y) : Nanos x y := by
  unfold nanos at h
  cases e : BigIntConversion.toBigInt x with
  | none => rw [e] at h; cases h
  | some a =>
    rw [e] at h
    have step := BigIntConversion.conversion_iff.mp e
    cases a with
    | value => cases h; exact .value step (validated _)
    | typeError => cases h; exact .type step
    | syntaxError => cases h; exact .syntax step
    | _ => cases h

inductive Converted : V → Number → Prop where
  | undef : Converted (.primitive .undef) .nan
  | null : Converted (.primitive .null) (.ofNat 0)
  | flag : Converted (.primitive (.flag b)) (.ofNat (if b then 1 else 0))
  | num : Converted (.primitive (.number n)) n

def scale (n : Number) : Outcome :=
  match ByteConversions.integer (.number n) with
  | none => .abrupt .range
  | some z => validate (z * 1000000)

def millis : V → Option Outcome
  | .primitive .undef => some (scale .nan)
  | .primitive .null => some (scale (.ofNat 0))
  | .primitive (.flag b) => some (scale (.ofNat (if b then 1 else 0)))
  | .primitive (.number n) => some (scale n)
  | .primitive (.big _) | .symbol _ => some (.abrupt .type)
  | _ => none

inductive Millis : V → Outcome → Prop where
  | big : Millis (.primitive (.big n)) (.abrupt .type)
  | symbol : Millis (.symbol i) (.abrupt .type)
  | reject : Converted x n → NumberOps.isInteger (.number n) = false → Millis x (.abrupt .range)
  | accept : Converted x n → NumberOps.Exact (.number n) z →
      Validated (z * 1000000) y → Millis x y

theorem scaled {x n} (cv : Converted x n) : Millis x (scale n) := by
  unfold scale
  cases eq : ByteConversions.integer (.number n) with
  | none => exact .reject cv (ByteConversions.absent_iff.mp eq)
  | some z => exact .accept cv (ByteConversions.integer_iff.mp eq) (validated _)

theorem millis_sound {x y} (h : millis x = some y) : Millis x y := by
  cases x with
  | object => cases h
  | symbol => cases h; exact .symbol
  | primitive v =>
    cases v with
    | undef => cases h; exact scaled .undef
    | null => cases h; exact scaled .null
    | flag => cases h; exact scaled .flag
    | number => cases h; exact scaled .num
    | big => cases h; exact .big
    | text => cases h

def run : Entry → V → Option Outcome
  | .millis => millis
  | .nanos | .ctor => nanos

def Steps : Entry → V → Outcome → Prop
  | .millis => Millis
  | .nanos | .ctor => Nanos

theorem steps {e x y} (h : run e x = some y) : Steps e x y := by
  cases e with
  | millis => exact millis_sound h
  | _ => exact nanos_sound h

theorem inside {e x n} (h : Steps e x (.created n)) : validInstant n = true := by
  cases e with
  | millis =>
    change Millis _ _ at h
    cases h with
    | accept _ _ ok => cases ok; assumption
  | _ =>
    change Nanos _ _ at h
    cases h with
    | value _ ok => cases ok; assumption

end JsProof.Test262.TemporalInstantInput
