import Test262FunctionMembershipCheck

/-! Retain all selected cases in script order. No checks are discharged by a test count. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def check (p : Program) := p.all Test.check

inductive Verified : Program → Prop where
  | nil : Verified []
  | cons {x : Test} {xs} : x.Valid → Verified xs → Verified (x::xs)

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (validated a) (ih b)

end JsProof.Test262.FunctionMembership
