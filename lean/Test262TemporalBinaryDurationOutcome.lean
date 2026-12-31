import Test262TemporalBinaryDurationSign

/-!
Classify each row by its observed assertion or unsuppressed completion. An exception is admissible only after successful conversion and a bounded exact sum.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {m : Method}

structure Row where
  arg : Bag
  expect : Option Text
  description : Text
  deriving Lean.ToExpr

def matchText (d : Duration) (s : Text) := smallHead d && decide (format d = s)

def operation : Method → Option Text → Duration → Bool
  | .fromBag,some s,d => matchText d s
  | .compare,none,_ => true
  | .clock sub,none,d => canSign sub d && (DurationTime.shift (.time {}) sub d).isSome
  | .arithmetic sub,x,d => canSign sub d &&
    match calculate sub d,x with
    | some none,none => true
    | some (some y),some s => matchText y s
    | _,_ => false
  | _,_,_ => false

def accepts (m : Method) (row : Row) : Bool :=
  decide (row.arg.source.normalized.natAbs = 1000000000 * 2^53) &&
    (convert row.arg).any (operation m row.expect)

/-- Source digits sum to the excluded endpoint. The Number values used
    by the script are strictly below it in absolute value. -/
def Below (a : Bag) (d : Duration) :=
  a.source.normalized.natAbs = 1000000000 * 2^53 ∧ Converted a d ∧
    d.normalized.natAbs < a.source.normalized.natAbs

variable {row : Row}

theorem accepted (h : accepts m row = true) :
    ∃ d, Below row.arg d ∧ operation m row.expect d = true := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨size,ok⟩ := h
  cases eq : convert row.arg with
  | none => rw [eq] at ok; cases ok
  | some d =>
    rw [eq] at ok
    have conv := BinaryDuration.converted eq
    exact ⟨d,⟨size,conv,by rw [size]; exact (Duration.within conv.slots.output).2.2.2⟩,ok⟩

inductive Outcome (strict : Bool) (r : Realm) (w : World S) (j : ObjectId)
    (a : Bag) (d : Duration) : Method → Option Text → World S → Prop where
  | copy {id z₁ text} : Convert r w j a d id z₁ → Print strict r z₁ id d text →
      Outcome strict r w j a d .fromBag (some text) z₁
  | compare {z} : Compare r w j a d z → Outcome strict r w j a d .compare none z
  | time {sub u z k p} : Prepare r w j a d sub u → DurationTime.Shift sub d (.time {}) p →
      Created r u ⟨p,0⟩ k z → Held r z ⟨p,0⟩ k →
      Outcome strict r w j a d (.clock sub) none z
  | range {sub u z} : Prepare r w j a d sub u → Balances sub d none →
      TemporalInvalid.Caught r u z → Outcome strict r w j a d (.arithmetic sub) none z
  | sum {sub u z k y s} : Prepare r w j a d sub u → Balances sub d (some y) →
      Created r u (point y) k z → Print strict r z k y s →
      Outcome strict r w j a d (.arithmetic sub) (some s) z

end JsProof.Test262.TemporalBinaryDuration
