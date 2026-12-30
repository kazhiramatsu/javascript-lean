import Test262FunctionEarlyEvalAttempt

/-! The same inherited strictness applies to the leading declaration
and every direct eval. The caller's Script need not have a declaration.
A sloppy-only witness therefore cannot be silently reused in strict code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

def begins (strict : Bool) : Option Head → Bool
  | none => true
  | some h => h.valid strict

def check (strict : Bool) (p : Program) :=
  begins strict p.lead && (!p.requests.isEmpty && p.requests.all (attempt strict))

structure Verified (strict : Bool) (p : Program) : Prop where
  declaration : ∀ h, p.lead = some h → h.Legal strict
  someCall : p.requests ≠ []
  chain : Calls strict p.requests p.requests.length

theorem verified {p : Program} (ok : check strict p = true) : Verified strict p := by
  obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nonempty,ran⟩ := Bool.and_eq_true_iff.mp tail
  refine ⟨?_,?_,calls ran⟩
  · intro h eq
    rw [eq] at first
    exact h.valid_iff.mp first
  · intro eq
    rw [eq] at nonempty
    cases nonempty

end JsProof.Test262.FunctionEarlyEval
