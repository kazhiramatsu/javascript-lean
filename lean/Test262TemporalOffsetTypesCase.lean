import Test262TemporalZoneTypes
import Test262TemporalWrong

/-!
ToOffsetString accepts only a String after ToPrimitive with the string
hint. A number, BigInt, boolean or null is a type error. A malformed
signed offset produces a range error regardless of the offset option.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)

inductive Entry where
  | relative (m : Method)
  | zoned (a : TemporalZoneBag.Kind)
  deriving DecidableEq, Lean.ToExpr

def Entry.site : Entry → Site
  | .relative m => m.site
  | .zoned a => a.site

def Entry.nested (b : Entry) := decide (b = .zoned .create)

def admitted (nested : Bool) : Sample → Bool
  | .scalar (.text x) => (ISO.numericOffset x).isNone
  | .scalar .null | .scalar (.number _) | .scalar (.big _) | .scalar (.flag _) => true
  | .symbol | .empty => nested
  | _ => false

structure Program where
  entry : Entry
  offsets : List Sample
  options : List Text
  deriving Lean.ToExpr

def modes (b : Entry) (xs : List Text) :=
  if b.nested then
    decide (0 < xs.length ∧ xs.length ≤ Arrays.maxLength) && xs.all TemporalInvalid.validOffset
  else xs.isEmpty

def check (p : Program) :=
  modes p.entry p.options && decide (0 < p.offsets.length ∧ p.offsets.length ≤ Arrays.maxLength) &&
    p.offsets.all (admitted p.entry.nested)

def expected (nested : Bool) : V → Fault
  | .primitive (.text _) => .range
  | .object _ => if nested then .range else .type
  | _ => .type

def parseOffset : V → Option Fault
  | .primitive (.text x) => if (ISO.numericOffset x).isNone then some .range else none
  | .object _ | .primitive .undef => none
  | _ => some .type

theorem listed (b : Entry) : b.site.target.Listed := by
  apply TemporalBuiltin.listed
  cases b <;> rename_i x <;> cases x <;> decide

end JsProof.Test262.TemporalOffsetTypes
