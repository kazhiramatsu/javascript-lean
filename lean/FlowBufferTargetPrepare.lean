import FlowClassOrdinarySet
import FlowBufferBuildFile
import Test262BufferTarget

/-!
Primitive replacements use ordinary [[Set]] for every possible old
value. Bound targets start with a fresh property definition. Only the
prepared heap is supplied to the constructor. Locals outside an empty
arguments array never reach it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferTargetComposition
open Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferTarget
open DataViewFlow (Trace)
open BufferBuildComposition (getterPlan getters construct)
variable {r : Request} {v : Objects.Value} {trial : Trial}
  {result : Step Fresh} {results : List (Step Fresh)} {strict : Bool}
  {p xs ys : BufferTarget.Program}


def replace (r : Request) (v : Objects.Value) : Code State (Objects.Completion Bool) :=
  Flow.OrdinaryAccess.set (getterPlan r) 3 protoKey v (.object 3) 1

theorem replaced (choice : r.target = .primitive v) (old : Objects.Value) :
    Trace (replace r v) (withOld r old) (.normal true) (setup r) := by
  rw [Trace,Flow.VM.execution_iff]
  exact (Flow.OrdinaryAccess.set_iff (getters r) 3 protoKey v (.object 3) 1).mpr
    (Objects.set_iff.mp (assignment choice old))

def prepare (r : Request) (old : Objects.Value) : Code Unit State :=
  match r.target with
  | .absent | .intrinsic => .blocked "expected an explicit newTarget"
  | .object => .done (setup r)
  | .primitive v =>
    (isolate (withOld r old) (replace r v)).bind fun
      | (.normal true,t) => .done t
      | _ => .blocked "prototype assignment failed"
  | .returnsArray | .throwsTest | .throwsDummy =>
    fetch (Objects.Properties.define {} protoKey {getter := some (some 8)}) fun fn =>
      .done ((withOld r old).setNode 3 fn)

theorem prepare_eq (r : Request) (old : Objects.Value) :
    effect (prepare r old) () = if valid r.target then some (setup r,()) else none := by
  rw [prepare]
  cases choice : r.target with
  | absent | intrinsic | object => rfl
  | primitive v =>
    dsimp only
    rw [Flow.Linear.sequence,isolate_eq,trace_iff.mp (replaced choice old)]
    rfl
  | returnsArray | throwsTest | throwsDummy =>
    all_goals
      obtain ⟨shared,t,n,m⟩ := r
      dsimp only at choice
      subst t
      rfl

theorem prepared {old : Objects.Value} {h : State} :
    Sample.Seen (prepare r old) h ↔ Prepared r ∧ h = setup r := by
  rw [Sample.Seen,trace_iff,prepare_eq,← prepared_iff]
  cases valid r.target with
  | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | true =>
    rw [ite_eq_left rfl,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,
        and_iff_right rfl,eq_comm]

end JsProof.Test262.BufferTargetComposition
