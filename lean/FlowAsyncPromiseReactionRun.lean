import FlowAsyncPromiseReactionJob

/-!
At a successful observation every recorded entry admits two separate
VM runs, the callback and settlement of its result. The handler can
append more jobs. All jobs count towards the shared fuel limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


abbrev Program := AsyncPromiseReaction.Program

def ready (strict : Bool) (p : Program) : Code World Config :=
  (core.lift id (scriptCode p strict)).bind fun out =>
    insist (decide (out = Async.unitResult)) (.done (p.config strict))

theorem ready_iff {strict : Bool} {p : Program} {first : Core} :
    effect (ready strict p) ⟨{},[]⟩ = some (p.config strict,⟨first,[]⟩) ↔
      p.launch strict = some (Async.unitResult,first) := by
  rw [ready,Flow.Linear.sequence,Flow.Linear.lift_eq]
  change (((effect (scriptCode p strict) {}).map _) >>= _) = _ ↔ _
  rw [script_eq]
  cases p.launch strict with
  | none => constructor <;> intro h <;> cases h
  | some a =>
    obtain ⟨r,t⟩ := a
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,id]
    by_cases hr : r = Async.unitResult
    · subst r
      rw [decide_eq_true rfl,insist,ite_eq_left rfl]
      constructor <;> intro h <;> cases h <;> rfl
    · rw [decide_eq_false hr,insist,ite_eq_right (by decide)]
      constructor
      · intro h; cases h
      · intro h; cases h; exact (hr rfl).elim

def checks (p : Program) (_ : Config) (_ : World) (_ : List Job) : List (World → Bool) :=
  [fun w => w.core.tasks.queue.isEmpty,
   fun w => w.core.tasks.unhandled.isEmpty,
   fun w => (List.range w.core.tasks.fresh).all (resolved w.core),
   fun w => (view w.core.trace).checks,
   fun w => decide ((view w.core.trace).reports = [Async.undef]),
   fun w => !p.helper || (!(view w.core.trace).sequence.isEmpty &&
     PromiseMethod.successive 0 (view w.core.trace).sequence)]

theorem checks_eq (p : Program) (cfg : Config) (s : World) (js : List Job) (last : World) :
    (checks p cfg s js).all (· last) = last.complete p := by
  simp only [checks,World.complete,tidy,List.all_cons,List.all_nil,Bool.and_assoc,Bool.and_true]

def Trace (strict : Bool) (p : Program) (last : World) :=
  ∃ first js, LinearJobs.Launch.Checked (ready strict p) processor (fun _ _ => 64) (checks p)
    ⟨{},[]⟩ (p.config strict) ⟨first,[]⟩ js last

theorem trace_iff (strict : Bool) (p : Program) (last : World) :
    Trace strict p last ↔ Success strict p last := by
  constructor
  · rintro ⟨s,js,h⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,ready_iff] at h
    exact ⟨⟨s,js,⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩,h.2⟩
  · rintro ⟨⟨s,js,run,le⟩,good⟩
    refine ⟨s,js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,ready_iff]
    exact ⟨⟨run.start,run.steps,le⟩,good⟩

theorem Trace.row {strict : Bool} {p : Program} {last : World} (run : Trace strict p last)
    (e : Entry) (member : e ∈ last.journal) :
    ∃ (s u t : Core), e.prior = s.trace ∧
      Flow.VM.Trace expansion (Flow.VM.start (deliver (p.config strict) e.job) s)
        (Flow.VM.start (.done e.result) u) ∧
      Flow.VM.Trace expansion (Flow.VM.start (settle e.job.1.dest e.result) u)
        (Flow.VM.start (.done ()) t) ∧ e.after = t.trace := by
  obtain ⟨s,u,t,orig,called,done,exit⟩ :=
    (((trace_iff ..).mp run).post.invocations e member).1.executed
  refine ⟨s,u,t,orig,?_,?_,exit⟩
  · rwa [Flow.Linear.trace_iff,deliver_eq]
  · rwa [Flow.Linear.store_trace,settle_eq]

theorem Trace.invocation {strict : Bool} {p : Program} {last : World} (run : Trace strict p last)
    (e : Entry) (member : e ∈ last.journal) (f : Frame) (invoked : e.frame = some f) :
    f.receiver = (if strict then Async.undef else globalValue) ∧
      f.arguments = [PromiseMethod.value e.job.2] ∧ f.arguments.length = 1 :=
  successful_receivers ((trace_iff ..).mp run) e member f invoked

end JsProof.Test262.AsyncPromiseReactionComposition
