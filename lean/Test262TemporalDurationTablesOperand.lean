import Test262TemporalDurationLimit
import Test262TemporalDurationString
import Test262TemporalStringPrecision
import ObjectTemporalDurationApply

/-!
The source row contains either an ISO duration string or an ordinary
property bag. A successful conversion witnesses every property read
in the prescribed order and the nonempty set of integral fields.
Validity of the resulting duration is checked separately.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)

def operand : Source → Option Duration
  | .text z => DurationLiteral.parse z
  | .bag xs =>
    if TemporalDurationReject.scan xs durationKeys &&
      TemporalDurationReject.present xs durationKeys then some (TemporalDurationReject.merge {} xs)
    else none

inductive Converted (w : World S) : Source → V → Duration → Prop where
  | text {z d} : DurationLiteral.Parsed z d → Converted w (.text z) (.primitive (.text z)) d
  | bag {xs j} : w.internal j = none → Access w j xs durationKeys → AnyField xs durationKeys →
      Converted w (.bag xs) (.object j) (TemporalDurationReject.merge {} xs)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}

theorem converted (clean : Pristine r fn w) (ready : Prepared r fn w a.input v)
    (ok : operand a = some d) : Converted w a v d := by
  cases a with
  | text z =>
    cases ready
    exact .text (DurationLiteral.parsed ok)
  | bag xs =>
    cases ready with
    | object h =>
      rw [operand] at ok
      split at ok
      next yes =>
        cases ok
        obtain ⟨scanned,has⟩ := Bool.and_eq_true_iff.mp yes
        exact .bag h.2 (TemporalDurationReject.access h clean scanned)
          (TemporalDurationReject.present_iff.mp has)
      next => cases ok

end JsProof.Test262.TemporalDurationTables
