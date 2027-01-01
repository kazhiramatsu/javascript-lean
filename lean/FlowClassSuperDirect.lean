import FlowClassSuperDispatch

/-! The ordinary constructors in the object model have independent
    primitive steps. No auxiliary state is needed by these steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Constructor
open Linear (Cell Code effect)
variable {S E C A V : Type}

def trivialCell : Cell S (S × Unit) where
  get s := (s,())
  put _ w := w.1
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def direct (ops : SuperCall.Ops S E C A V) (target : C) : Code S (SuperCall.Exit E V) :=
  trivialCell.embed (call ops (primitive ops.arguments)
    (fun fn args newTarget => primitive (fun s => ops.construct s fn args newTarget)) target)

theorem direct_effect (ops : SuperCall.Ops S E C A V) (target : C) (s : S) :
    effect (direct ops target) s = some (SuperCall.run ops target s) := by
  rw [direct,Cell.embedded]
  dsimp only [trivialCell]
  rw [call_effect (primitive_models _) (fun _ _ _ => primitive_models _)]
  rfl

theorem direct_iff {ops : SuperCall.Ops S E C A V} {target : C} {s t : S} {out} :
    VM.Trace Linear.expansion (VM.start (direct ops target) s)
      (VM.start (.done out) t) ↔ SuperCall.Evaluates ops target s (out,t) := by
  rw [Linear.trace_iff,direct_effect,Option.some.injEq,SuperCall.run_iff]

end JsProof.Flow.Constructor
