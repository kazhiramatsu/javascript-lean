import FlowEvalGlobalBegin
import FlowEvalPreflightGate
import FlowAnnexEvalAction

/-!
Apply the same read-only preflight to the actual global descriptor
table. A duplicate ordinary declaration picks the last body before
allocating the function. A var declaration checks for an existing
binding before its initializer can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalGlobalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store globals readGlobal
  readGlobal_eq)
variable {s t u w z : State} {caller strict direct : Bool} {x : String} {v : V}
open EvalGlobal (Scenario Claim Prior Attributes)
variable {p : Scenario} {program : EvalGlobal.Code} {claim : Claim}


open EvalGlobal (definitions choose)
open AnnexEvalComposition (allocate allocate_eq invoke invoke_eq)

def decision (direct strict : Bool) (program : EvalGlobal.Code) :
    Code State EvalPreflight.Verdict :=
  .read fun s => (isolate ({globalObj := s.globals,outer := []} : EvalPreflight.State)
      (EvalPreflightComposition.gate {} direct strict ⟨false,program.declarations⟩)).bind
    fun result => .done result.1

theorem decision_eq (direct strict : Bool) (program : EvalGlobal.Code) (s : State) :
    effect (decision direct strict program) s =
      some (EvalGlobal.gate direct strict program s,s) := by
  rw [decision,effect,sequence,isolate_eq,EvalPreflightComposition.gate_eq];rfl

def instantiate (program : EvalGlobal.Code) : Code State Unit :=
  match choose (definitions program) with
  | none => declare "x" true
  | some b => (allocate b).bind fun i => publish "f" (.object i)

theorem instantiate_eq (program : EvalGlobal.Code) (s : State) :
    store (instantiate program) s = EvalGlobal.instantiate program s := by
  rw [instantiate,EvalGlobal.instantiate]
  cases choose (definitions program) with
  | none => exact declare_eq ..
  | some b =>
    rw [store_bind,allocate_eq]
    exact publish_eq ..

theorem instantiate_iff :
    Trace (instantiate program) s () t ↔ EvalGlobal.instantiate program s = some t := by
  rw [Trace,store_trace,instantiate_eq]

theorem selected {b} (won : program.selected = some b) (hit : Trace (instantiate program) s () t) :
    ∃ i u, Trace (allocate b) s i u ∧ Trace (publish "f" (.object i)) u () t ∧
      Trace (readGlobal "f") t (.object i) t ∧ Trace (invoke (.object i)) t b.value t := by
  obtain ⟨published,visible,called⟩ :=
    EvalGlobal.created_function won (instantiate_iff.mp hit)
  have eq := allocate_eq b s
  refine ⟨_,_,trace_iff.mpr eq,publish_iff.mpr published,?_,?_⟩
  · rw [Trace,trace_iff,readGlobal_eq,visible];rfl
  · rw [Trace,trace_iff,invoke_eq,called];rfl

theorem last_wins {first last}
    (hit : Trace (instantiate (.duplicate first last)) s () t) :
    ∃ i, i = s.functions.heap.nodes.length + 1 ∧
      t.functions.heap.nodes.length = i + 1 ∧
      Trace (invoke (.object i)) t (.primitive (.text last)) t := by
  obtain ⟨i,u,alloc,published,_,called⟩ := selected rfl hit
  obtain ⟨id,nodes,_⟩ := AnnexEvalComposition.fresh alloc
  refine ⟨_,id,?_,called⟩
  rw [(publish_iff.mp published).frame]
  exact nodes

theorem prior_var {d} (hit : s.globals.own (key "x") = some d) (initializer) :
    Trace (instantiate (.binding initializer)) s () s :=
  instantiate_iff.mpr (EvalGlobal.preserved_var hit initializer)

def initializer : EvalGlobal.Code → Code State Unit
  | .binding (some n) => write "x" (num n)
  | _ => .done ()

theorem initializer_eq (program : EvalGlobal.Code) (s : State) :
    store (initializer program) s = EvalGlobal.initializeVar program s := by
  cases program with
  | binding v =>
    cases v with
    | none => rfl
    | some n => exact write_eq ..
  | _ => rfl

end JsProof.Test262.EvalGlobalComposition
