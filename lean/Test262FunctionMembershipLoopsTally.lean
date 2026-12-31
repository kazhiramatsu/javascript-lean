import Test262FunctionMembershipLoopsCount

/-! Count all true and false outcomes after each iteration. A transition increments exactly one lexical variable and preserves the other. -/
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

structure State where
  heap : Store
  yes : Nat
  no : Nat

inductive Tick (h : Store) : Bool → State → State → Prop where
  | yes {old a b} : CountedLoop.Increment a → Tick h true ⟨old,a,b⟩ ⟨h,a+1,b⟩
  | no {old a b} : CountedLoop.Increment b → Tick h false ⟨old,a,b⟩ ⟨h,a,b+1⟩

theorem tick_total {h v s t} (step : Tick h v s t) : t.yes + t.no = s.yes + s.no + 1 := by
  cases step with
  | yes => exact Nat.succ_add _ _
  | no => rfl

end JsProof.Test262.FunctionMembershipLoops
