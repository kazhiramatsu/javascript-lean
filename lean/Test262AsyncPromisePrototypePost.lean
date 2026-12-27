import Test262AsyncPromisePrototypeRun

/-!
After deleting then the retained reaction cannot reread that property. The registered callbacks receive the genuine resolution. The single host notification, all settled results and the untouched prototype setter are independent requirements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open PromiseMethod (World Job Tag)
open Async (Outcome)

def answer (w : World) (id : Nat) : Option Outcome :=
  match w.tasks.lookup id with
  | some (.settled r) => some r
  | _ => none

theorem answer_iff {w : World} {id : Nat} {r : Outcome} :
    answer w id = some r ↔ w.tasks.lookup id = some (.settled r) := by
  unfold answer
  cases w.tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some p =>
    cases p with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

def Snapshot.complete (s : Snapshot) : Bool :=
  decide (s.last.verdict = .complete) && s.last.host.reports == [Async.undef] &&
  decide (answer s.last s.start.watcher = some Async.unitResult) &&
  decide (answer s.last s.start.tail = some Async.unitResult) &&
  (List.range s.last.tasks.fresh).all (fun i => (answer s.last i).isSome)

def File.Success (f : File) (s : Snapshot) := f.Execution s ∧ s.complete = true

def File.check (f : File) := f.run.any Snapshot.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ s, f.Success s := by
  unfold check
  constructor
  · intro ok
    cases run : f.run with
    | none => rw [run] at ok; cases ok
    | some s =>
      rw [run] at ok
      exact ⟨s,(f.run_iff s).mp run,ok⟩
  · rintro ⟨s,run,ok⟩
    rw [(f.run_iff s).mpr run]
    exact ok

structure File.Post (f : File) (s : Snapshot) : Prop where
  arrival : Arrived f s.start s.notified
  fixed : s.last.tasks.lookup s.start.group.cap.dest = some (.settled f.change.expected)
  ignored : ∀ later, s.last.attempt s.start.group.cap later = some s.last
  watcher : s.last.tasks.lookup s.start.watcher = some (.settled Async.unitResult)
  tail : s.last.tasks.lookup s.start.tail = some (.settled Async.unitResult)
  settled : ∀ id ∈ List.range s.last.tasks.fresh, ∃ r, s.last.tasks.lookup id = some (.settled r)
  drained : s.last.tasks.queue = []
  handled : s.last.tasks.unhandled = []
  checks : s.last.host.checks = true
  reports : s.last.host.reports = [Async.undef]

variable {f : File} {s : Snapshot}

theorem File.Execution.fixed (run : f.Execution s) :
    s.last.tasks.lookup s.start.group.cap.dest = some (.settled f.change.expected) ∧
    ∀ later, s.last.attempt s.start.group.cap later = some s.last := by
  have a := run.arrived
  obtain ⟨_,_,_,jobs,_⟩ := run
  have kept : s.last.claimed.contains s.start.group.cap.token = true :=
    (PromiseMethod.job_effects jobs).kept a.claimed
  exact ⟨PromiseMethod.settled jobs a.allocated a.settled,PromiseMethod.ignored kept⟩

theorem File.Success.post (ok : f.Success s) : f.Post s := by
  obtain ⟨run,valid⟩ := ok
  obtain ⟨fixed,ignored⟩ := run.fixed
  unfold Snapshot.complete at valid
  obtain ⟨valid,slots⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨valid,watcher⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨valid,reports⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨idle,_,_,handled,checked,_⟩ :=
    (PromiseMethod.World.verdict_iff s.last).mp (of_decide_eq_true valid)
  refine ⟨run.arrived,fixed,ignored,answer_iff.mp (of_decide_eq_true watcher),
    answer_iff.mp (of_decide_eq_true tail),?_,idle,handled,checked,beq_iff_eq.mp reports⟩
  intro id member
  have done : (answer s.last id).isSome = true := AsyncPromiseOrder.every slots id member
  cases read : answer s.last id with
  | none => rw [read] at done; cases done
  | some r => exact ⟨r,answer_iff.mp read⟩

theorem File.Success.getter {hook : Hook} (ok : f.Success s)
    (shape : f.change = .inherited hook) :
    get s.start.heap result thenKey = some (.normal .undef,s.start.heap) ∧
    s.start.heap.extra = (if hook = .get then [access] else []) ∧
    s.last.tasks.lookup s.start.group.cap.dest = some (.settled hook.expected) := by
  have heap := ok.post.arrival.heap
  have answer := ok.post.fixed
  rw [shape] at heap answer
  rw [heap]
  cases hook <;> exact ⟨rfl,rfl,answer⟩

theorem File.Success.index {v : Values.Datum} (ok : f.Success s) (shape : f.change = .indexed v) :
    s.start.heap.extra = [] ∧ s.start.heap.node proto = some setterObject ∧
    get s.start.heap result zero = some (.normal (cell v f.kind),s.start.heap) ∧
    get s.start.heap source zero = some (.normal (.primitive v),s.start.heap) := by
  have heap := ok.post.arrival.heap
  rw [shape] at heap
  rw [heap]
  exact (protected_output f.kind v).2

end JsProof.Test262.AsyncPromisePrototype
