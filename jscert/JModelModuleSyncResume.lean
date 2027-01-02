import JModelModuleLogic
import FlowModuleDeferredGraphSuspend
import JModelModuleSyncCheck
import Test262ModuleSyncRun

/-!
Locate the failed demand between the resume reaction and completion.
Asynchronous execution must produce exactly one correctly named resume
message and only its completion reaction after the check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SyncResume

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleSync
open ModuleDeferredGraph (Promises ended awaited)
open Flow (Runs)
open Flow.Linear (machine effect fetch insist)

variable {p : ModuleSync.Program} {e : ModuleSync.Event} {x : String} {s : Promises}

def pop (name : String) : Flow.Linear.Code Promises Unit :=
  .read fun q => match q.queue with
    | [(.resume actual id .undef,out)] =>
      insist (actual == name && id == 0 && decide (out = awaited))
        (.write {q with queue := []} (.done ()))
    | _ => .blocked "expected a single resume job"

def resume (name : String) :=
  (ModuleDeferredGraphComposition.start name .undef).bind fun _ => pop name

theorem resume_iff : Runs machine (resume x) {} () s ↔ ModuleSync.resume x = some s := by
  rw [Flow.Linear.runs_iff,resume,Flow.Linear.sequence,ModuleDeferredGraphComposition.start_eq,
    ModuleSync.resume]
  cases ModuleDeferredGraph.start {} x .undef with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some q =>
    rw [Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_bind,Option.bind_some,pop,effect]
    have refused {v : Option (Unit × Promises)} {u : Option Promises}
        (a : v = none) (b : u = none) : v = some ((),s) ↔ u = some s := by
      rw [a,b]
      exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    rcases q.queue with _ | ⟨⟨kind,out⟩,tail⟩
    · exact refused rfl rfl
    cases kind with
    | complete => exact refused rfl rfl
    | resume name id v =>
      cases v <;> try exact refused rfl rfl
      cases tail with
      | cons => exact refused rfl rfl
      | nil =>
        dsimp only [insist,guard]
        cases (name == x && id == 0 && decide (out = awaited)) with
        | false => exact refused rfl rfl
        | true => exact ⟨fun h => congrArg (fun p : Unit × Promises => some p.2) (Option.some.inj h),
            fun h => by cases h; rfl⟩

def settle : Flow.Linear.Code Promises Unit :=
  .read fun s => fetch (s.settle 0 ended) fun t => .write t (.done ())

def Reported (x : String) (s : Promises) :=
  ∃ t, Runs machine settle s () t ∧ t.queue = [(.complete x,ended)] ∧ t.unhandled = []

theorem reported_iff : Reported x s ↔ completes x s = true := by
  simp only [Reported,Flow.Linear.runs_iff,settle,effect,Flow.Linear.lookup,
    completes,Id.run,pure]
  cases s.settle 0 ended with
  | none => simp
  | some q =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    constructor
    · rintro ⟨t,eq,queue,none⟩
      cases eq
      rw [queue]
      change (decide (x = x) && decide (ended = ended) && q.unhandled.isEmpty) = true
      rw [none,decide_eq_true (Eq.refl x),decide_eq_true (Eq.refl ended)]
      rfl
    · intro h
      rcases queue : q.queue with _ | ⟨⟨kind,out⟩,tail⟩ <;> rw [queue] at h
      · contradiction
      cases kind with
      | resume => contradiction
      | complete name =>
        cases tail with
        | cons => contradiction
        | nil =>
          change (decide (name = x) && decide (out = ended) && q.unhandled.isEmpty) = true at h
          simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
          obtain ⟨⟨rfl,rfl⟩,empty⟩ := h
          exact ⟨q,rfl,queue,empty⟩

def Positioned (p : ModuleSync.Program) (e : ModuleSync.Event) (s : Promises) :=
  match e.route with
  | .self | .eager => s = ({} : ModuleDeferredGraph.Promises)
  | .demand => SyncCheck.Answer (linked p) [] [e.executing] true ∧ s = ({} : ModuleDeferredGraph.Promises)
  | .continuation => Runs machine (resume e.executing) {} () s ∧ Reported e.executing s ∧
    SyncCheck.Answer (after p e) [] [e.executing] true

theorem between_iff : Positioned p e s ↔ Between p e s := by
  constructor
  · intro h
    unfold Positioned at h
    cases route : e.route with
    | self => rw [route] at h; exact .self route h
    | eager => rw [route] at h; exact .eager route h
    | demand =>
      rw [route] at h
      exact .forced route (SyncCheck.answer_iff.mp h.1) h.2
    | continuation =>
      rw [route] at h
      exact .resumed route (resume_iff.mp h.1) (reported_iff.mp h.2.1)
        (SyncCheck.answer_iff.mp h.2.2)
  · intro h
    unfold Positioned
    cases h with
    | self a b | eager a b => rw [a]; exact b
    | forced a b c => rw [a]; exact ⟨SyncCheck.answer_iff.mpr b,c⟩
    | resumed a b c d =>
      rw [a]
      exact ⟨resume_iff.mpr b,reported_iff.mpr c,SyncCheck.answer_iff.mpr d⟩

end JsProof.JSCert.Registered.SyncResume
