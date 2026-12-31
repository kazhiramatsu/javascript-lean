import Test262FunctionMembershipLoopsRead

/-! A successful check entails the actual operation sequence of each selected block along with the exact final tally. -/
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

theorem single_moving {n a b yes no} (ok : check [.moving n a b yes no] = true) :
    Runs n (Body a b) 0 ⟨linked,0,0⟩ ⟨reset,yes,no⟩ := by
  have good : Moving n a b yes no :=
    validated (s:=.moving n a b yes no) (Bool.and_eq_true_iff.mp ok).1
  exact good.2.2.2.2

end JsProof.Test262.FunctionMembershipLoops
