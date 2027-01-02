import FlowEvalBuiltinAccess
import FlowForInWalk

/-!
All own and inherited names are skipped. This proves the exact
terminal store for every effectful loop body, including a body that
would fail on the first emitted name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

open Flow.ForInLoop (Actions walk)

def own : Action := .read fun h =>
  fetch (h.node evalId) fun o =>
    fetch (o.own lengthKey) fun d =>
      require (d = lengthDescriptor ∧ d.enumerable = false) (.done ())

def keys (call : Calls Unit) (body : Actions Unit) : Action :=
  own.bind fun _ =>
    (declare "result").bind fun _ =>
      (save call "result" success).bind fun _ =>
        (walk body 8 (Objects.ForIn.start evalId)).bind fun names =>
          require (names = []) (read call 7 (key "result") 1 success)

theorem silent (body : Actions Unit) :
    Trace (walk body 8 (Objects.ForIn.start evalId)) (saved "result" success) []
      (saved "result" success) := by
  rw [Trace,trace_iff]; rfl

theorem enumerated (call body) : Trace (keys call body) initial () (saved "result" success) := by
  have found : Trace own initial () initial := by rw [Trace,trace_iff]; rfl
  refine then_iff.mpr ⟨_,found,then_iff.mpr ⟨_,created _,then_iff.mpr ⟨_,stored ..,
    bind_iff.mpr ⟨_,_,silent body,?_⟩⟩⟩⟩
  exact Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,Flow.VM.execution_iff.mp
    (read_iff.mpr (EvalBuiltin.var_saved call "result" success).2.2)⟩)

theorem keys_iff {body} : Trace (keys call body) initial () t ↔
    EvalBuiltin.EnumerableCheck call ∧ t = saved "result" success :=
  ⟨fun ran => ⟨EvalBuiltin.enumerable call,(unique ran (enumerated ..)).2⟩,
    fun ⟨_,eq⟩ => eq.symm ▸ enumerated ..⟩

end JsProof.Test262.EvalBuiltinComposition
