import JModelAsyncHelperDispatch
import JModelAsyncDriver
import Test262AsyncFromHelpers

/-!
The launch checks the opening counter before any FIFO dequeue. The final trace includes the concrete settlement identities and preserves a disjoint caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Helper
open Test262 Flow.Linear FromSyncComposition
open AsyncFromHelpers (World Kind Log Site first adopt waiting succeed failure)

def before (p : AsyncFromHelpers.Program) : Task :=
  (launch p).bind fun _ => .read fun s =>
    if p.measure s = p.opening then .done () else .blocked "opening counter"

theorem before_iff {p : AsyncFromHelpers.Program} {s : World} :
    store (before p) initial = some s ↔ p.start = some s ∧ p.measure s = p.opening := by
  rw [before,store_then,launch_eq]
  cases p.start with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_read]
    by_cases eq : p.measure u = p.opening
    · rw [ite_eq_left eq]
      constructor
      · intro h; change some u = some s at h; cases h; exact ⟨rfl,eq⟩
      · rintro ⟨h,_⟩; cases h; rfl
    · rw [ite_eq_right eq]
      constructor
      · intro h; cases h
      · rintro ⟨h,match'⟩; cases h; exact (eq match').elim

abbrev Jobs := List (AsyncFromSync.Job AsyncFromHelpers.Kind)
variable {W : Type} {w : W} {p : AsyncFromHelpers.Program} {s t : World} {js : Jobs}

def Path (w : W) (p : AsyncFromHelpers.Program) (s : World) (js : Jobs) (t : World) :=
  LinearJobs.Trace (AsyncDriver.processor (handles p).processor)
    (Cell.right.embed (before p)) (fun u => p.post u.2) (w,initial) (w,s) js (w,t)

theorem path_iff : Path w p s js t ↔
    p.start = some s ∧ p.measure s = p.opening ∧ Reactions.Runs p.machine s js t ∧
    AsyncFromHelpers.Post p t ∧ t.tasks.queue = [] := by
  rw [Path,AsyncDriver.framed,and_iff_right rfl]
  change FromSyncComposition.Trace (handles p) (before p) p.post initial s js t ↔ _
  constructor
  · intro h
    obtain ⟨begin,run,ok⟩ := FromSyncComposition.trace_iff.mp h
    exact ⟨(before_iff.mp begin).1,(before_iff.mp begin).2,run,
      (p.post_iff t).mp ok,h.quiet⟩
  · rintro ⟨start,measure,run,post,_⟩
    exact FromSyncComposition.trace_iff.mpr ⟨before_iff.mpr ⟨start,measure⟩,run,
      (p.post_iff t).mpr post⟩

theorem budget (h : Path w p s js t) (n : Nat) :
    p.machine.run s n = some t ↔ js.length ≤ n :=
  LinearJobs.Trace.budget (AsyncDriver.framed.mp h).2 n

theorem witness (h : Path w p s js t) :
    t.extra.reactions = AsyncFromHelpers.schedule p.scenario ∧
    t.requests = p.requests ∧ t.events = p.plan.flatMap AsyncFromSync.Step.events ∧
    t.extra.probes = p.expected ∧ t.extra.reports = [none] ∧
    t.tasks.unhandled = [] ∧ t.tasks.queue = [] := by
  obtain ⟨_,_,_,ok,idle⟩ := path_iff.mp h
  exact ⟨ok.observed.reactions,ok.observed.requests,ok.observed.ordered,ok.observed.trace,
    ok.reports,ok.handled,idle⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {strict : Bool} {src : String} :
    AsyncFromHelpers.Pass strict src ↔ Accepted sys w AsyncFromHelpers.lexAll
      AsyncFromHelpers.parse strict src (fun p => ∃ s js t, Path w p s js t) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => path_iff.symm))

end JsProof.JSCert.Registered.Helper
