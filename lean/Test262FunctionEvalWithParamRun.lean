import Test262FunctionEvalWithParamRead

/-! The execution result and the harness operand must agree. This expression domain contains only undefined, references and booleans. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def Verified (p : Program) :=
  ∃ b, compile p.source = some b ∧ Defaulted true b [] p.expected

theorem exact (p : Program) : check p = true ↔ Verified p := by
  constructor
  · intro h
    unfold check at h
    cases ok : compile p.source with
    | none => rw [ok] at h; cases h
    | some b =>
      simp only [ok,evaluated] at h
      exact ⟨b,ok,(defaulted _ _).mpr (Option.some.inj (of_decide_eq_true h)).symm⟩
  · rintro ⟨b,ok,run⟩
    simp only [check,ok,evaluated,(defaulted _ _).mp run,decide_true]

theorem verified {p} (ok : check p = true) : Verified p := (exact p).mp ok

end JsProof.Test262.FunctionEvalWithParam
