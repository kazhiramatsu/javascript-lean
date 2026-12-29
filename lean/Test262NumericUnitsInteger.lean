import Test262NumericUnitsFloat

/-!
The common precision premise is exactly one implementation decision for magnitude 71 at radix 36. No other discretionary radix or number is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open NumericPrefix (Call Policy)
open NumericText (Digits digit scan power)
open NumericSpaces (Steps)

def integer (u : Nat) : NumericRadix.Event :=
  ⟨[49,90,u],36,false,71⟩

theorem ended (ok : tests .integer u = true) :
    NumericPrefix.Reads 36 0 0 [49,90,u] ⟨71,2,[u]⟩ := by
  apply NumericPrefix.digits_iff.mp
  change NumericPrefix.digits 36 71 2 [u] = _
  rw [NumericPrefix.digits,integer_boundary ok]

theorem integer_good (small : u < 65536) (ok : tests .integer u = true) :
    (integer u).Good := by
  have valid : Objects.Strings.allowed [49,90,u] = true := by
    change (decide (u < 65536) && true && true) = true
    rw [decide_eq_true small]
    rfl
  exact ⟨by change 2 ≤ 36;decide,by change 36 ≤ 36;decide,by change 71 ≤ 2^53;decide,valid,rfl,
    by change 3 ≤ 1024;decide,[49,90,u],_,rfl,ended ok,by change 2 ≠ 0;decide,rfl⟩

def Assumes (k : Kind) (p : Policy) :=
  match k with
  | .floating => True
  | .integer => p 36 71 = some 71

theorem literal (k : Kind) : Assumes k NumericPrefix.literal := by
  cases k
  · exact True.intro
  · rfl

theorem integer_call (small : u < 65536) (ok : tests .integer u = true)
    (exact : Assumes .integer p) :
    (integer u).call.Effect p (.ofNat 71) :=
  NumericRadix.Event.invocation (integer_good small ok) (fun _ => exact)

theorem rejected (small : u < 65536) (ok : tests .integer u = true) :
    (integer u).call.eval NumericPrefix.reject = none := by
  apply NumericRadix.Event.not_prescribed (integer_good small ok)
  change ¬ NumericPrefix.prescribed 36 71
  decide

end JsProof.Test262.NumericUnits
