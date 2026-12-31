import Test262ArgumentLengthViewReads

/-! The generic application law covers both shrinking and extending the apparent list. It does not assume a nullary invocation target. No indexed lookup may be skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def callable (_ : Store) (id : ObjectId) := decide (id = 5)
def arguments := FunctionDispatch.Request.apply (.object subject)

theorem forward {strict : Bool} {xs : List V} {n budget : Nat} {out : Outcome Unit V} (call : FunctionDispatch.Invoke Unit)
    (small : xs.length ≤ Arrays.maxLength) (room : n ≤ Arrays.maxLength) (allowed : n ≤ budget)
    (target : call (heap (changed strict xs n)) 5 (.primitive .null) (values xs 0 n) = some out) :
    let h := heap (changed strict xs n)
    FunctionDispatch.run callable (provide ops budget) call h (.primitive .null)
      arguments (.object 5) = some out :=
  (FunctionDispatch.callable (show callable (heap (changed strict xs n)) 5 = true from rfl)).mpr
    (.called (collected_iff.mpr (collected strict xs n budget small room allowed)) target)

theorem insufficient (strict xs n budget) (small : xs.length ≤ Arrays.maxLength)
    (room : n ≤ Arrays.maxLength) (short : budget < n) :
    provide ops budget (heap (changed strict xs n)) subject = none := by
  refine FunctionDispatch.Effects.cannot_skip (collected strict xs n n small room (Nat.le_refl _)) ?_
  rw [size]
  exact short

theorem leading (x n) : Arguments.atIndex (values [x] 0 (n+1)) 0 = some x := rfl

theorem missingTail (x k n i) (idx : i < n) :
    Arguments.atIndex (values [x] (k+1) n) i = some .undef := by
  induction n generalizing k i with
  | zero => exact False.elim (Nat.not_lt_zero _ idx)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (k+1) i (Nat.lt_of_succ_lt_succ idx)

theorem filled (x n i) (idx : i < n) :
    Arguments.atIndex (values [x] 0 (n+1)) (i+1) = some .undef :=
  missingTail x 0 n i idx

end JsProof.Test262.ArgumentLengthView
