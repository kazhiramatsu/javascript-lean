import ObjectRegExpLegacyAccess
import Test262UriBitsArithmetic

/-! The nine property names of the source loop are justified using
Number comparison, decimal rendering and the exact increment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyKeys
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess

open JsProof.Test262.Compound.ArithmeticNumber (run)

def counter (n : Nat) := Number.ofNat n

def Enters (d : Digit) : Prop :=
  let n := counter d.number
  n.le (counter 9) = true ∧
  (NumberText.render n).map (fun u => [36] ++ u) = some (Name.capture d).units ∧
  run n (counter 1) .add = some (counter (d.number+1))

theorem enters (d : Digit) : Enters d := by
  refine ⟨?_,?_,?_⟩
  · rw [counter,counter,Number.natural_le (by cases d <;> decide) (by decide)]
    exact decide_eq_true (Digit.range d).2
  · cases d <;> decide +kernel
  · exact UriBits.add (by cases d <;> decide)

inductive Visits (P : Name → Prop) : Nat → List Digit → Prop where
  | stop {n} (done : (counter n).le (counter 9) = false) : Visits P n []
  | step {d ds} (guarded : Enters d) (checked : P (.capture d))
      (next : Visits P (d.number+1) ds) : Visits P d.number (d::ds)

theorem nine {P : Name → Prop} (body : ∀ d, P (.capture d)) : Visits P 1 digits :=
  .step (enters .one) (body .one)
   (.step (enters .two) (body .two)
   (.step (enters .three) (body .three)
   (.step (enters .four) (body .four)
   (.step (enters .five) (body .five)
   (.step (enters .six) (body .six)
   (.step (enters .seven) (body .seven)
   (.step (enters .eight) (body .eight)
   (.step (enters .nine) (body .nine) (.stop rfl)))))))))

end JsProof.Test262.RegExpLegacyKeys
