import Test262Number
import Test262TemporalDurationReject

/-!
The tenths token 1.5 and unary negation denote finite binary64
values. Establish their exact rational values at the common 2^-1074
scale, then rule out any possible integral result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

open Values (Number)
open NumberOps (isInteger Ratio Exact)
set_option exponentiation.threshold 4096

def number (negative : Bool) := Number.fromMagnitude negative 0x3ff8000000000000

def value (negative : Bool) : V := .primitive (.number (number negative))

theorem negate : (number false).negate = number true := rfl

theorem exact (neg : Bool) :
    Ratio (.number (number neg)) (if neg then -15 else 15) 10 := by
  cases neg
  · exact ⟨by decide, (3 * 2^1073 : Int),rfl,by decide⟩
  · exact ⟨by decide,-(3 * 2^1073 : Int),rfl,by decide⟩

theorem not_integral (neg : Bool) : isInteger (.number (number neg)) = false := by
  cases neg <;> decide

theorem no_integer (neg : Bool) (z : Int) : ¬ Exact (.number (number neg)) z := by
  intro h
  have yes := h.integer
  rw [not_integral] at yes
  cases yes

def gate (r : Realm) (w : World S) (n : Number)
    (rest : Number → World S → Objects.Completion V × World S) :=
  if isInteger (.number n) then rest n w else TemporalInvalid.raiseRange r w

theorem fail_before_next (r : Realm) (w : World S) (neg : Bool) (rest) :
    gate r w (number neg) rest = TemporalInvalid.raiseRange r w := by
  rw [gate,not_integral]
  rfl

end JsProof.Test262.TemporalFraction
