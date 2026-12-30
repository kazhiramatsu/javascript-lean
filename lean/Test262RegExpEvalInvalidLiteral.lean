import Test262LiteralEval

/-! One direct intrinsic eval call. The input must itself be a closed
Script consisting only of an ASCII-spelled string literal. The host
may deny dynamic compilation and cannot supply the returned value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalInvalid
open Objects
open Values (Text)

structure Argument where
  source : Text
  result : Text
  deriving Repr, Lean.ToExpr

def argument (source : Text) : Option Argument := do
  return ⟨source,← LiteralEval.single source⟩

def Argument.check (a : Argument) := decide (LiteralEval.single a.source = some a.result)

def Executed (a : Argument) : Prop :=
  LiteralEval.Literal a.source a.result ∧
  ∀ allow : Text → Bool, LiteralEval.evaluate allow a.source =
    if allow a.source then some a.result else none

theorem admitted {a : Argument} (ok : a.check = true) : Executed a := by
  unfold Argument.check at ok
  have hit := of_decide_eq_true ok
  exact ⟨LiteralEval.literal hit,fun _ => by rw [LiteralEval.evaluate,hit]⟩

theorem fixed {a : Argument} (ok : Executed a) :
    LiteralEval.evaluate (fun s => decide (s = a.source)) a.source = some a.result := by
  rw [ok.2]
  simp

theorem distinct {a : Argument} (other : s ≠ a.source) :
    LiteralEval.evaluate (fun t => decide (t = a.source)) s = none :=
  LiteralEval.refused (decide_eq_false other)

end JsProof.Test262.RegExpEvalInvalid
