import Test262FunctionStrictCallerRead

/-! Quantify the callable layout. Keep the specification layout and the split implementation layout distinguishable in the final state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStrictCaller
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open ThrowType (Accessors Store Invocation invoke pair proto initial functionObject standard splitLayout
  thrower callable addRestricted installed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def Verified (p : Program) :=
  ∀ layout, Active layout → pairOf layout p.first p.second ∧
    execute layout p = some (true,finalState layout p.first p.second)

theorem answer (p : Program) :
    check p = (p.first.typeError && p.second.typeError) := by
  rw [check,observation common]
  rfl

theorem verified {p} (ok : check p = true) : Verified p := by
  rw [answer] at ok
  have both := Bool.and_eq_true_iff.mp ok
  intro layout live
  refine ⟨sequence live _ _,?_⟩
  rw [observation live,ok,ite_eq_left both.1]

theorem exact {p} : check p = true ↔ Verified p := by
  refine ⟨verified,fun ok => ?_⟩
  rw [check,(ok _ common).2]
  rfl

theorem observed {p} (ok : check p = true) :
    execute splitLayout p = some (true,finalState splitLayout p.first p.second) :=
  (verified ok _ split_active).2

end JsProof.Test262.FunctionStrictCaller
