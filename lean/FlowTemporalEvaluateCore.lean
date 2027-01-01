import FlowTemporalReadOnly

/-!
Executable projection of the closed-query plans used by Temporal.
The machine has Unit replies and no possible requests. This structural
fold consumes neither a candidate state nor a fuel bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPlans
open Flow (Runs)
variable {W A B : Type} {sys : Machine W} {s t : W} {a : A}
  {f : Code W A}

def evaluate : Code W A → W → Option (A × W)
  | .done x,w => some (x,w)
  | .blocked _,_ => none
  | .read k,w => evaluate (k w) w
  | .write u x,_ => evaluate x u
  | .request q _,_ => nomatch q

theorem evaluates_iff : Runs sys f s a t ↔ evaluate f s = some (a,t) := by
  induction f generalizing s with
  | done =>
    rw [Runs.done_iff,evaluate,Option.some.injEq,Prod.mk.injEq]
  | blocked => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | read k ih => exact Runs.read_iff.trans (ih s)
  | write _ _ ih => exact Runs.write_iff.trans ih
  | request q _ => exact nomatch q

theorem computed : Trace f s a t ↔ evaluate f s = some (a,t) :=
  trace_iff.trans evaluates_iff

theorem chain (x : Code W A) (k : A → Code W B) (s : W) :
    evaluate (x.bind k) s = (evaluate x s >>= fun p => evaluate (k p.1) p.2) := by
  induction x generalizing s with
  | done | blocked => rfl
  | read g ih => exact ih s s
  | write u _ ih => exact ih u
  | request q _ => exact nomatch q

end JsProof.Test262.TemporalPlans
