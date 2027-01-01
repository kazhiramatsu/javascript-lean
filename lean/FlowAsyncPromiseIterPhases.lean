import FlowAsyncPromiseIterQueue

/-! Phase-constrained execution can pause before inspection or report.
    Its relation includes pending and failed runs, in particular an
    empty race with no queued reaction and no host notification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

variable {f : File} {s t : World}

def step (f : File) (label : Phase) : Code Unit :=
  .read fun s =>
    match s.batch.ledger.queue with
    | [] => .blocked "no pending reaction"
    | (job,r)::tail =>
      guardStep (job.phase == label) <|
        .write ⟨s.effects,s.batch.shift tail⟩ (handler f (job,r))

theorem step_iff {label : Phase} :
    Runs (vm f) (step f label) s () t ↔
      AsyncPromiseIter.advance f s.effects s.batch label = some t.batch ∧ t.effects = s.effects := by
  have exactStep : Action (vm f) (step f label) s (AsyncPromiseIter.advance f s.effects s.batch label) := by
    apply Action.read
    rw [AsyncPromiseIter.advance]
    cases s.batch.ledger.queue with
    | nil => exact Action.blocked
    | cons task more =>
      obtain ⟨job,r⟩ := task
      apply Action.guard
      exact fun {_} => Runs.write_iff.trans (handler_exact f (job,r))
  rw [exactStep]
  constructor
  · rintro ⟨b,ok,rfl⟩; exact ⟨ok,rfl⟩
  · obtain ⟨log,b⟩ := t
    rintro ⟨ok,same⟩
    change log = s.effects at same
    exact ⟨b,ok,by rw [same]⟩

def Segment (f : File) (s : World) (labels : List Phase) (t : World) :=
  Flow.VM.Trace (expansion f) (Flow.VM.start (Flow.Series.compile (step f) labels) s)
    (Flow.VM.start (.done ()) t)

theorem segment_iff {labels : List Phase} :
    Segment f s labels t ↔
      AsyncPromiseIter.Runs f s.effects s.batch labels t.batch ∧ t.effects = s.effects := by
  rw [Segment,Flow.VM.execution_iff,← AsyncPromiseIter.drain_iff]
  induction labels generalizing s with
  | nil =>
    rw [Flow.Series.empty,AsyncPromiseIter.drain,Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · obtain ⟨l,b⟩ := s
      obtain ⟨log,t⟩ := t
      change b = t ∧ log = l → _
      rintro ⟨rfl,rfl⟩
      rfl
  | cons head tail ih =>
    rw [Flow.Series.cons,AsyncPromiseIter.drain]
    constructor
    · rintro ⟨u,first,rest⟩
      obtain ⟨job,keep⟩ := step_iff.mp first
      obtain ⟨run,same⟩ := ih.mp rest
      rw [job,← keep]
      exact ⟨run,same⟩
    · rintro ⟨ok,same⟩
      obtain ⟨u,head,tail⟩ := AsyncPromiseIter.bindSome ok
      exact ⟨⟨s.effects,u⟩,step_iff.mpr ⟨head,rfl⟩,ih.mpr ⟨tail,same⟩⟩

theorem append {first rest : List Phase} :
    Segment f s (first ++ rest) t ↔ ∃ u, Segment f s first u ∧ Segment f u rest t :=
  Flow.Series.trace_append

def runPhases (f : File) : Code Unit :=
  (start f).bind fun items => Flow.Series.compile (step f) (AsyncPromiseIter.plan f.op items)

def Execution (f : File) (last : Batch) :=
  ∃ log, Flow.VM.Trace (expansion f) (Flow.VM.start (runPhases f) initial)
    (Flow.VM.start (.done ()) ⟨log,last⟩)

theorem execution_iff {last : Batch} : Execution f last ↔ f.Execution last := by
  constructor
  · rintro ⟨log,run⟩
    obtain ⟨items,w,first,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨a,b,prepared,launched,rfl,rfl⟩ := start_iff.mp first
    exact ⟨a,b,prepared,launched,(segment_iff.mp (Flow.VM.execution_iff.mpr rest)).1⟩
  · rintro ⟨a,b,prepared,launch,steps⟩
    exact ⟨a.effects,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨a.result,⟨a.effects,b⟩,start_iff.mpr ⟨a,b,prepared,launch,rfl,rfl⟩,
        Flow.VM.execution_iff.mp (segment_iff.mpr ⟨steps,rfl⟩)⟩)⟩

theorem run_iff {last : Batch} : f.run = some last ↔ Execution f last :=
  (f.run_iff last).trans execution_iff.symm

end JsProof.Test262.AsyncPromiseIterComposition
