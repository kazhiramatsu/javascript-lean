import Test262TemporalDurationReject
import ObjectTemporalDurationParse

/-!
A successful duration parse can still yield an invalid duration. For
property bags, read all fields and convert their integral values first.
Neither representation accepts a grammar failure or a missing field as
evidence of exceeding the limits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

inductive Source where
  | text (value : Text)
  | bag (fields : Fields)
  deriving Lean.ToExpr

def Source.input : Source → Argument
  | .text s => .basic (.text s)
  | .bag xs => .fresh (.literal xs)

def banned : Source → Bool
  | .text s => (DurationLiteral.parse s).any fun d => !d.valid
  | .bag xs => decide (TemporalDurationReject.outcome {} xs = some .range)

structure Row where
  arg : Source
  description : Text
  deriving Lean.ToExpr

inductive Fails (w : World S) : Source → V → Duration → Prop where
  | string {s d} : DurationLiteral.Parsed s d → d.valid = false →
      Fails w (.text s) (.primitive (.text s)) d
  | bag {xs j} : Rejected w j {} xs .range →
      Fails w (.bag xs) (.object j) (TemporalDurationReject.merge {} xs)

variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {arg : Source} {v : V} {row : Row} {ys : List Row}

theorem fails (clean : Pristine r fn w) (found : Prepared r fn w arg.input v)
    (bad : banned arg = true) : ∃ d, Fails w arg v d := by
  cases arg with
  | text s =>
    cases found
    rw [banned] at bad
    cases h : DurationLiteral.parse s with
    | none => rw [h] at bad; cases bad
    | some d =>
      rw [h] at bad
      exact ⟨_,.string (DurationLiteral.parsed h) (by
        change (!d.valid) = true at bad
        cases hit : d.valid <;> first | rfl | rw [hit] at bad; cases bad)⟩
  | bag xs =>
    cases found with
    | object h => exact ⟨_,.bag (TemporalDurationReject.rejected h clean (of_decide_eq_true bad))⟩

theorem Fails.outside {d} (h : Fails w arg v d) : d.valid = false := by
  cases h with
  | string _ invalid => exact invalid
  | bag evidence =>
    cases evidence.2.2 with
    | range _ invalid => exact invalid

def create (r : Realm) (w : World S) (d : Duration)
    (k : Duration → World S → TemporalInvalid.ResultOf S) :=
  if d.valid then k d w else TemporalInvalid.raiseRange r w

theorem Fails.stops {d} (h : Fails w arg v d) (r : Realm) (k) :
    create r w d k = TemporalInvalid.raiseRange r w := by
  rw [create,h.outside]
  rfl

end JsProof.Test262.TemporalDurationLimit
