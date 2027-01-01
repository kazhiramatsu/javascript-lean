import FlowAsyncForbiddenBody

/-!
Install promise 0 and settle it with the body outcome. Attach the
comparison before the final notification. Each allocation is visible
to the action that settles a promise or subscribes a handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

open AsyncForbidden (Tasks response opened)

def tasks (s : State) (v : Tasks) : State :=
  {s with runtime := {s.runtime with tasks := v}}

def allocate (next : Tasks → Option Tasks) : Code Unit := .read fun s =>
  .write (tasks s s.runtime.tasks.alloc) <|
    .read fun u => fetch (next u.runtime.tasks) fun updated => .write (tasks u updated) (.done ())

def schedule (generator ok : Bool) : Code Unit :=
  (allocate fun pool => pool.settle 0 (response generator ok)).bind fun _ =>
  (allocate fun pool => pool.subscribe 0 .compare).bind fun _ =>
  allocate fun pool => pool.subscribe 1 .notify

variable {s t : State} {g ok : Bool} {p : AsyncForbidden.Program} {h : Own}

theorem allocate_iff {next : Tasks → Option Tasks} :
    Runs machine (allocate next) s () t ↔
      ∃ v, next s.runtime.tasks.alloc = some v ∧ tasks s v = t := by
  rw [allocate,Runs.read_iff,Runs.write_iff,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨v,done,last⟩; cases Runs.write_iff.mp last; exact ⟨v,done,rfl⟩
  · rintro ⟨v,done,rfl⟩; exact ⟨v,done,.write .done⟩

theorem schedule_iff :
    Runs machine (schedule g ok) s () t ↔
      ∃ a b c, s.runtime.tasks.alloc.settle 0 (response g ok) = some a ∧
        a.alloc.subscribe 0 .compare = some b ∧
        b.alloc.subscribe 1 .notify = some c ∧ tasks s c = t := by
  rw [schedule,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,rest⟩
    obtain ⟨a,settled,rfl⟩ := allocate_iff.mp first
    obtain ⟨⟨⟩,_,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨b,compare,rfl⟩ := allocate_iff.mp second
    obtain ⟨c,notify,rfl⟩ := allocate_iff.mp last
    exact ⟨a,b,c,settled,compare,notify,rfl⟩
  · rintro ⟨a,b,c,settled,compare,notify,rfl⟩
    exact ⟨(),_,allocate_iff.mpr ⟨a,settled,rfl⟩,
      Runs.bind_iff.mpr ⟨(),_,allocate_iff.mpr ⟨b,compare,rfl⟩,
        allocate_iff.mpr ⟨c,notify,rfl⟩⟩⟩

theorem scheduling (s : State) (fresh : s.runtime = ⟨{},[]⟩) (g ok : Bool) :
    Runs machine (schedule g ok) s () {s with runtime := opened g ok} := by
  rw [schedule_iff,fresh]
  obtain ⟨host,phase,w⟩ := s
  cases fresh
  cases g <;> cases ok <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩

def launch (p : AsyncForbidden.Program) : Code Observation :=
  (body p).bind fun result =>
    (schedule p.target.generator result.2).bind fun _ => .done result.1

def launched (p : AsyncForbidden.Program) (h : Own) : State :=
  {committed p h with runtime := opened p.target.generator (p.bodyOK h)}

theorem launch_run (ready : Safe p) (h : Own) :
    Runs machine (launch p) (active p h) (p.observation h) (launched p h) :=
  Runs.bind_iff.mpr ⟨_,_,body_run ready h,Runs.bind_iff.mpr
    ⟨_,_,scheduling (committed p h) rfl _ _,.done⟩⟩

theorem launch_iff {o : Observation} (ready : Safe p) :
    Runs machine (launch p) (active p h) o t ↔
      o = p.observation h ∧ t = launched p h := by
  constructor
  · exact fun run => run.deterministic (launch_run ready h)
  · rintro ⟨rfl,rfl⟩; exact launch_run ready h

theorem pending {o : Observation} (ready : Safe p) (run : Runs machine (launch p) (active p h) o t) :
    t.runtime.tasks.lookup 0 = some (.settled (response p.target.generator o.ok)) ∧
    t.runtime.tasks.lookup 1 = some (.pending [.notify]) ∧
    t.runtime.tasks.lookup 2 = some (.pending []) ∧
    t.runtime.tasks.queue = [(.compare,response p.target.generator o.ok)] ∧
    t.runtime.tasks.unhandled = [] := by
  obtain ⟨rfl,rfl⟩ := (launch_iff ready).mp run
  exact (AsyncForbidden.registration _ _).2

end JsProof.Test262.AsyncForbiddenComposition
