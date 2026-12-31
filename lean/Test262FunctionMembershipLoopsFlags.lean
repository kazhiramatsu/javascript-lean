import Test262FunctionMembershipLoopsRounds

/-! Only exact integer loop domains are accepted. Empty outer loops are excluded to keep every asserted answer observable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

def valid : Section → Bool
  | .short n m b => decide (n ≤ 2^53 ∧ 0 < m ∧ m ≤ 2^53 ∧ b = live n)
  | .moving n a b y z => decide (a < b ∧ b < n ∧ n ≤ 2^53 ∧ y = b-a ∧ z = a+(n-b))
  | .pair n x y | .group n x y => decide (0 < n ∧ n ≤ Arrays.maxLength ∧ x = true ∧ y = true)

def Correct : Section → Prop
  | .short n m b => ShortChecks n m b
  | .moving n a b y z => Moving n a b y z
  | .pair n x y => PairChecks n x y
  | .group n x y => GroupChecks n x y

theorem validated {s} (ok : valid s = true) : Correct s := by
  cases s with
  | short n m b =>
    obtain ⟨ni,_,mi,rfl⟩ := of_decide_eq_true ok
    exact shortChecks ni mi
  | moving n a b y z =>
    obtain ⟨first,second,small,rfl,rfl⟩ := of_decide_eq_true ok
    exact moving first second small
  | pair n x y =>
    obtain ⟨_,small,rfl,rfl⟩ := of_decide_eq_true ok
    exact pairChecks small
  | group n x y =>
    obtain ⟨_,small,rfl,rfl⟩ := of_decide_eq_true ok
    exact groupChecks small

end JsProof.Test262.FunctionMembershipLoops
