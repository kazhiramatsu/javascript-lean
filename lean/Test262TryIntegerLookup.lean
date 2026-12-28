import Test262TryIntegerEffect
import ObjectCompoundEnv

/-!
Project the missing-name transition from ordinary environment records. The arbitrary suffix may include the string concatenation, the source-level throw or a later property assignment. None executes after this abrupt GetValue. The newly allocated error heap is preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryInteger
open JsProof.Objects (Heap Outcome)
open JsProof.Objects.Compound (chain)
open JsProof.Objects.Compound.Env (Context Record resolve read)
variable {S A : Type}

def leftOperand (c : Context S) (scope : List Record) (h : Heap S)
    (suffix : Record × Objects.Value → Heap S → Option (Outcome S A)) :=
  chain (resolve c h scope) fun r t => chain (read c t r) suffix

theorem missing_stops {c : Context S} {scope h t err u}
    (unbound : resolve c h scope = some (.normal none,t))
    (fresh : c.referenceError t = (err,u))
    (suffix : Record × Objects.Value → Heap S → Option (Outcome S A)) :
    leftOperand c scope h suffix = some (.throwValue err,u) := by
  rw [leftOperand,unbound]
  change chain (Objects.Compound.Env.missing c t) suffix = _
  rw [Objects.Compound.Env.missing,fresh]
  rfl

theorem missing_effect {c : Context S} {scope h t err u}
    (unbound : resolve c h scope = some (.normal none,t))
    (fresh : c.referenceError t = (err,u))
    (suffix : Record × Objects.Value → Heap S → Option (Outcome S A))
    (n : Values.Number) (expected : Bool) (s : Effects) :
    leftOperand c scope h suffix = some (.throwValue err,u) ∧
      body n true expected s = some (.thrown .missing,s) :=
  ⟨missing_stops unbound fresh suffix,enters_empty ..⟩

end JsProof.Test262.TryInteger
