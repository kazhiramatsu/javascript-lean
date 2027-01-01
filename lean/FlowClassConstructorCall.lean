import FlowClassSuperDirect

/-! Compose full argument and constructor subprograms without exposing
    any implementation scratch space at the call site. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Constructor
open Linear (Code Cell effect)
variable {S E C A V : Type}

def invoke (ops : SuperCall.Ops S E C A V)
    (args : Code S (Except E A)) (create : C → A → C → Code S (Except E V))
    (target : C) : Code S (SuperCall.Exit E V) :=
  trivialCell.embed (call ops (Cell.left.embed args)
    (fun fn values goal => Cell.left.embed (create fn values goal)) target)

theorem embedded {W : Type} {program : Code S (Except E A)}
    {run : S → SuperCall.Reply S E A} (same : ∀ s, effect program s = some (run s)) :
    Models (X := W) (Cell.left.embed program) run := by
  intro s x
  rw [Cell.embedded]
  dsimp only [Cell.left]
  rw [same]
  rfl

variable {ops : SuperCall.Ops S E C A V}
  {args : Code S (Except E A)} {create : C → A → C → Code S (Except E V)}

theorem invoke_effect (arguments : ∀ s, effect args s = some (ops.arguments s))
    (build : ∀ fn values goal s, effect (create fn values goal) s =
      some (ops.construct s fn values goal)) (target : C) (s : S) :
    effect (invoke ops args create target) s = some (SuperCall.run ops target s) := by
  rw [invoke,Cell.embedded]
  dsimp only [trivialCell]
  rw [call_effect (embedded arguments) (fun fn values goal => embedded (build fn values goal))]
  rfl

theorem invoke_iff (arguments : ∀ s, effect args s = some (ops.arguments s))
    (build : ∀ fn values goal s, effect (create fn values goal) s =
      some (ops.construct s fn values goal)) {target s status t} :
    VM.Trace Linear.expansion (VM.start (invoke ops args create target) s)
      (VM.start (.done status) t) ↔ SuperCall.Evaluates ops target s (status,t) := by
  rw [Linear.trace_iff,invoke_effect arguments build,Option.some.injEq,SuperCall.run_iff]

end JsProof.Flow.Constructor
