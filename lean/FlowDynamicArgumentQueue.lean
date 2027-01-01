import FlowModuleLocals
import Test262DynamicArgumentFinish

/-!
Unlike a drain loop, each suspension here consumes exactly one FIFO
entry. A pending import subscribes first. An awaited string subscribes
after settlement. Both attach the outer observer at the first suspension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion)
open Flow (Runs)

def changePool (f : Pool → Option Pool) : Code Machine Unit :=
  .read fun m => fetch (f m.pool) fun p => .write {m with pool := p} (.done ())

theorem changePool_eq (f : Pool → Option Pool) (m : Machine) :
    effect (changePool f) m = (f m.pool).map (fun p => ((),{m with pool := p})) := by
  rw [changePool,effect]
  cases f m.pool <;> rfl

def resume (tag : Reaction) (r : Async.Outcome) :=
  commit fun m => pop m tag r

theorem head {tag : Reaction} {r : Async.Outcome} {s t : Machine}
    (run : Runs machine (resume tag r) s () t) :
    s.pool.queue = (tag,r) :: t.pool.queue ∧ t.pool.table = s.pool.table ∧
    t.pool.fresh = s.pool.fresh ∧ t.observer = s.observer :=
  popped ((ModuleLocals.exact_step (value := pop s tag r) (commit_eq (fun m => pop m tag r) s)).mp run)

def enqueue (v : Values.Text) : Code Machine Unit :=
  .read fun m =>
    (changePool fun s => s.alloc.settle m.pool.fresh (textResult v)).bind fun _ =>
      changePool fun s => s.subscribe m.pool.fresh .resumeText

theorem enqueue_eq (m : Machine) (v : Values.Text) :
    effect (enqueue v) m = (textJobs m.pool v).map (fun p => ((),{m with pool := p})) := by
  rw [enqueue,effect,Flow.Linear.sequence,changePool_eq,textJobs]
  rcases m.pool.alloc.settle m.pool.fresh (textResult v) with _|s
  · rfl
  · exact changePool_eq (fun p => p.subscribe m.pool.fresh .resumeText) {m with pool := s}

def prepareOperand : Pending → Code Machine Operand
  | .ready raw => .done raw
  | .wait v => (enqueue v).bind fun _ => (commit attach).bind fun _ =>
      (resume .resumeText (textResult v)).bind fun _ => .done (.text v)

theorem operand_eq (m : Machine) (p : Pending) :
    effect (prepareOperand p) m = operand m p := by
  cases p with
  | ready => rfl
  | wait v =>
    rw [prepareOperand,Flow.Linear.sequence,enqueue_eq,operand]
    rcases textJobs m.pool v with _|pending
    · rfl
    · dsimp only [Option.map,Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,commit_eq]
      rcases attach {m with pool := pending} with _|watching
      · rfl
      · dsimp only [Option.map,Bind.bind,Option.bind]
        rw [Flow.Linear.sequence,resume,commit_eq]
        cases pop watching .resumeText (textResult v) <;> rfl

theorem awaited {m t : Machine} {v : Values.Text} {raw : Operand}
    (run : Runs machine (prepareOperand (.wait v)) m raw t) :
    raw = .text v ∧ ∃ (pending : Pool) (watching : Machine),
      pending.queue = m.pool.queue ++ [(.resumeText,textResult v)] ∧
      attach {m with pool := pending} = some watching ∧
      watching.pool.queue = (.resumeText,textResult v) :: t.pool.queue := by
  rw [Flow.Linear.runs_iff,operand_eq] at run
  obtain ⟨result,p,w,ready,sub,queue⟩ := text_resumed run
  have sent := text_queued m.pool v
  rw [ready] at sent
  exact ⟨result,p,w,Option.some.inj sent,sub,queue⟩

def listen (id : Nat) : Code Machine Unit :=
  (changePool fun p => p.subscribe id .resumeNamespace).bind fun _ => commit attach

theorem listen_eq (s : Machine) (id : Nat) :
    effect (listen id) s = (waitFor s id).map (Prod.mk ()) := by
  rw [listen,Flow.Linear.sequence,changePool_eq,waitFor]
  rcases s.pool.subscribe id .resumeNamespace with _|p
  · rfl
  · exact commit_eq _ _

def fulfill (id : Nat) : Code Machine Unit :=
  (changePool fun p => p.settle id (namespaceResult id)).bind fun _ =>
    resume .resumeNamespace (namespaceResult id)

theorem fulfill_eq (s : Machine) (id : Nat) :
    effect (fulfill id) s = (deliver s id).map (Prod.mk ()) := by
  rw [fulfill,Flow.Linear.sequence,changePool_eq,deliver]
  rcases s.pool.settle id (namespaceResult id) with _|p
  · rfl
  · exact commit_eq (fun m => pop m .resumeNamespace (namespaceResult id)) {s with pool := p}

end JsProof.Test262.DynamicArgumentComposition
