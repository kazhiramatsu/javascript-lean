import Test262FunctionFinallyReturnRead

/-! The caller advances to the next reassignment only after the previous assertion succeeded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)
open JsProof.Test262.Runtime (Lexeme Tokens)

def check : Program → Bool
  | [] => true
  | c::cs => c.fn.statement.valid false false && (test c && check cs)

inductive Verified : Program → Prop
  | done : Verified []
  | more {c cs} : c.fn.statement.valid false false = true → Checked c → Verified cs →
      Verified (c::cs)

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp r
    exact .more a (checked b) (ih r)

end JsProof.Test262.FunctionFinallyReturn
