import Test262FunctionMembershipLoopsFlags

/-! Each block creates fresh lexical function bindings. Sloppy legacy outer bindings are never read after a block completes. Custom methods and all changes are confined to the current block. -/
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

inductive PerSection : Program → Prop where
  | done : PerSection []
  | step : Correct x → PerSection xs → PerSection (x::xs)

def check (p : Program) := p.all valid

def Verified (p : Program) :=
  Picked FunctionMembership.initial FunctionMembership.fnCtor (key "prototype") 1 ∧
    Picked FunctionMembership.initial 1 tag method ∧ PerSection p

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨FunctionMembership.methods.1,FunctionMembership.methods.2.1,?_⟩
  induction p with
  | nil => exact .done
  | cons s p ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (validated h) (ih t)

end JsProof.Test262.FunctionMembershipLoops
