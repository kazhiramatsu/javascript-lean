import FlowAsyncPromiseIterPhases

/-! The accepting program drains the actual queue. It checks every
    created capability and emits the full job history only after the
    selected listener has passed and generated one success notice. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

variable {s t : World} {f : File} {m : System} {items : Items} {history seen : List Turn}

def settled (p : Ledger) (index : Nat) : Bool :=
  match p.lookup index with
  | some (.settled _) => true
  | _ => false

def retired (indices : List Nat) (history : List Turn) : Code (List Turn) :=
  match indices with
  | [] => .done history
  | i::ids => .read fun w => guardStep (settled w.ledger i) (retired ids history)

theorem retired_iff {indices : List Nat} :
    Runs m (retired indices history) s seen t ↔
      indices.all (settled s.ledger) = true ∧ history = seen ∧ s = t := by
  induction indices with
  | nil => rw [retired,Runs.done_iff,List.all_nil,and_iff_right rfl]
  | cons i ids ih =>
    rw [retired,Runs.read_iff,guard_iff,ih,List.all_cons,Bool.and_eq_true,and_assoc]

def terminal (f : File) (items : Items) (history : List Turn) : Code (List Turn) :=
  guardStep (history.map phase == AsyncPromiseIter.plan f.op items) <|
    .read fun w =>
      guardStep w.ledger.queue.isEmpty <|
      guardStep w.ledger.unhandled.isEmpty <|
      guardStep w.batch.inspected.isSome <|
      guardStep (w.batch.verdict == some .verified) <|
      guardStep (w.batch.notices == [true]) <|
        retired (List.range w.ledger.fresh) history

theorem terminal_iff :
    Runs m (terminal f items history) s seen t ↔
      history.map phase = AsyncPromiseIter.plan f.op items ∧ s.batch.complete = true ∧
        history = seen ∧ s = t := by
  rw [terminal,guard_iff,beq_iff_eq,Runs.read_iff,guard_iff,guard_iff,guard_iff,guard_iff,
    guard_iff,retired_iff,Batch.complete,Batch.quiet]
  simp only [Bool.and_eq_true,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,g,h,i,k⟩
    exact ⟨a,b,c,h,d,e,g,i,k⟩
  · rintro ⟨a,b,c,h,d,e,g,i,k⟩
    exact ⟨a,b,c,d,e,g,h,i,k⟩

def program (f : File) : Code (List Turn) :=
  (start f).bind fun items => (scheduler f).drain.bind (terminal f items)

def Trace (f : File) (history : List Turn) (t : World) :=
  Flow.VM.Trace (expansion f) (Flow.VM.start (program f) initial)
    (Flow.VM.start (.done history) t)

def Success (f : File) (last : Batch) : Prop := ∃ history log, Trace f history ⟨log,last⟩

theorem Trace.unique (a : Trace f history s) (b : Trace f seen t) :
    history = seen ∧ s = t :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem trace_iff : Trace f history t ↔
    ∃ a b, AsyncPromiseIter.prepare f.input = some a ∧ f.start a = some b ∧
      Reactions.Runs (engine f) ⟨a.effects,b⟩ history t ∧
      history.map phase = AsyncPromiseIter.plan f.op a.result ∧ t.batch.complete = true := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨items,u,startup,jobs⟩
    obtain ⟨a,b,read,launch,rfl,rfl⟩ := start_iff.mp startup
    obtain ⟨raw,v,drain,tail⟩ := Runs.bind_iff.mp jobs
    obtain ⟨order,complete,rfl,rfl⟩ := terminal_iff.mp tail
    exact ⟨a,b,read,launch,(installed _).exact.mp drain,order,complete⟩
  · rintro ⟨a,b,read,launch,jobs,order,done⟩
    exact ⟨a.result,⟨a.effects,b⟩,start_iff.mpr ⟨a,b,read,launch,rfl,rfl⟩,
      Runs.bind_iff.mpr ⟨history,t,(installed _).exact.mpr jobs,
        terminal_iff.mpr ⟨order,done,rfl,rfl⟩⟩⟩

theorem success_iff {last : Batch} : Success f last ↔ f.Success last := by
  constructor
  · rintro ⟨history,log,trace⟩
    obtain ⟨a,b,read,launched,jobs,order,done⟩ := trace_iff.mp trace
    have run := (scheduled jobs).1
    rw [order] at run
    exact ⟨⟨a,b,read,launched,run⟩,done⟩
  · rintro ⟨⟨a,b,read,launched,run⟩,done⟩
    obtain ⟨history,trace,order⟩ := drained run (Batch.complete_post done).1
    exact ⟨history,a.effects,trace_iff.mpr ⟨a,b,read,launched,trace,order,done⟩⟩

end JsProof.Test262.AsyncPromiseIterComposition
