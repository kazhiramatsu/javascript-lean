import FlowEvalPreflightPrepare
import FlowGeneratorMetaCreate

/-!
The successful fragment supports one bare var x. An empty completion
retains the original directive when present. Other declaration shapes
are supported on failed preflight without silently accepting an
unimplemented successful branch. Errors allocate in a separate world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


def commit : Destination → Code Object Unit
  | .privateEval => .done ()
  | .global => .read fun g => require (g.own (key "x") = none) (declare (key "x") true)
  | .caller => .blocked "unsupported successful caller declaration"

theorem commit_eq (d : Destination) (s : State) :
    store (commit d) s.globalObj = EvalPreflight.commit d s := by
  cases d with
  | privateEval | caller => rfl
  | global =>
    rw [commit,store_read,store_require,EvalPreflight.commit]
    exact continue_eq fun _ => declare_eq ..

def install (d : Destination) (b : Body) : Code State EvalResult.Completion :=
  require (b.declarations = [⟨.binding,"x"⟩]) <|
    (global.lift id (commit d)).bind fun _ =>
      (modify fun s : State => {s with creation := some (d,"x",.undef)}).bind fun _ =>
        .done (if b.directive then .normal (str "use strict") else .empty)

theorem install_eq (d : Destination) (b : Body) (s : State) :
    effect (install d b) s = EvalPreflight.install d b s := by
  rw [install,require_eq,EvalPreflight.install]
  apply continue_eq
  intro _
  rw [resume,lift_store]
  change ((store (commit d) s.globalObj).map _ >>= _) = _
  rw [commit_eq]
  cases EvalPreflight.commit d s <;> rfl

def world : Projection GeneratorMeta.World State :=
  projection State.world (fun s w => {s with world := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def fail (e : ErrorKind) : Code State EvalResult.Completion :=
  (world.lift id (GeneratorMetaComposition.fresh .plain e.instanceObject)).bind fun i =>
    .done (.thrown (.object i))

theorem fail_eq (e : ErrorKind) (s : State) :
    effect (fail e) s = some (EvalPreflight.failure e s) := rfl

def applyGate (b : Body) : Verdict → Code State EvalResult.Completion
  | .ready d => install d b
  | .syntaxError => fail .syntaxError
  | .typeError => fail .typeError

def emit (sc : Scope) : EvalTransfer.Compiler Body State := fun direct strict b =>
  (gate sc direct strict b).bind (applyGate b)

theorem modeled (sc : Scope) : EvalTransfer.Models (EvalPreflight.engine sc) (emit sc) := by
  intro direct strict b s
  change effect _ s = EvalPreflight.evaluate sc direct strict b s
  rw [emit,sequence,gate_eq,EvalPreflight.evaluate]
  cases EvalPreflight.code direct strict sc b s with
  | ready d => exact install_eq d b s
  | _ => rfl

theorem failure_iff (cause : EvalPreflight.code direct strict sc b s = error.verdict) :
    Trace (emit sc direct strict b) s c t ↔ EvalPreflight.failure error s = (c,t) := by
  rw [Trace,trace_iff,modeled sc]
  change EvalPreflight.evaluate sc direct strict b s = _ ↔ _
  rw [(EvalPreflight.abort cause).1,Option.some.injEq]

theorem no_writes (cause : EvalPreflight.code direct strict sc b s = error.verdict)
    (hit : Trace (emit sc direct strict b) s c t) :
    t.globalObj = s.globalObj ∧ t.outer = s.outer ∧ t.creation = s.creation ∧
      ∃ i, c = .thrown (.object i) ∧ s.world.heap.node i = none ∧
        t.world.heap.node i = some error.instanceObject ∧
        GeneratorMeta.Chain t.world.heap (error.ctor+1) i 12 true ∧
        ∀ k o, s.world.heap.node k = some o → t.world.heap.node k = some o := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((failure_iff cause).mp hit)
  exact ⟨rfl,rfl,rfl,EvalPreflight.failure_heap error s⟩

end JsProof.Test262.EvalPreflightComposition
