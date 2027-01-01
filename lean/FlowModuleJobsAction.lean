import FlowSeriesFinite
import FlowModuleAsyncSuspend
import Test262ModuleJobsProof

/-! Each suspension resumes through the real module FIFO. In particular
the array mutation by push occurs before a suspension on its return value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleJobsComposition
open ModuleAsync (World V Outcome normal)
open ModuleAsyncComposition (Task Command started attach suspend)
open Flow.Linear (effect store expansion machine)
open Flow (Runs)

def pause (fuel : Nat) (v : V) : Command :=
  (suspend fuel v).bind fun
    | .fulfilled _ => .done ()
    | .rejected _ => .blocked "rejected wait"

def perform (fuel : Nat) : ModuleJobs.Operation → Command
  | .push x => .read fun s => .write (ModuleAsync.push s (.text x)) (.done ())
  | .suspend d => pause fuel (.scalar d)
  | .waitLength x => .read fun s =>
    let (length,t) := ModuleAsync.pushResult s (.text x)
    .write t (pause fuel length)

variable {s t u : World} {v : V} {op : ModuleJobs.Operation}
  {xs ys : List ModuleJobs.Operation} {n k : Nat}

theorem pause_iff :
    Runs machine (pause n v) s () t ↔ ∃ out, effect (suspend n v) s = some (.fulfilled out,t) := by
  rw [pause,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,run,last⟩
    cases r with
    | rejected => cases last
    | fulfilled out => cases last; exact ⟨out,Flow.Linear.runs_iff.mp run⟩
  · rintro ⟨out,h⟩; exact ⟨_,_,Flow.Linear.runs_iff.mpr h,.done⟩

theorem more (run : Runs machine (pause n v) s () t) (le : n ≤ k) :
    Runs machine (pause k v) s () t := by
  obtain ⟨out,h⟩ := pause_iff.mp run
  exact pause_iff.mpr ⟨out,ModuleAsyncComposition.suspend_more h le⟩

theorem stable : Flow.Series.Finite.Stable expansion perform := by
  intro m n x s t run le
  cases x with
  | push => exact run
  | suspend => exact more run le
  | waitLength =>
    rw [perform,Runs.read_iff,Runs.write_iff] at run ⊢
    exact more run le

theorem pause_exists :
    (∃ fuel, Runs machine (pause fuel v) s () t) ↔
      ∃ out, ModuleAsync.Resumed s v (.fulfilled out) t := by
  constructor
  · rintro ⟨fuel,run⟩
    obtain ⟨out,hit⟩ := pause_iff.mp run
    exact ⟨out,ModuleAsyncComposition.resume_iff.mp ⟨fuel,Flow.Linear.trace_iff.mpr hit⟩⟩
  · rintro ⟨out,h⟩
    obtain ⟨fuel,run⟩ := ModuleAsyncComposition.resume_iff.mpr h
    exact ⟨fuel,pause_iff.mpr ⟨out,Flow.Linear.trace_iff.mp run⟩⟩

theorem action_iff :
    (∃ fuel, Runs machine (perform fuel op) s () t) ↔ ModuleJobs.Action s op t := by
  constructor
  · rintro ⟨fuel,h⟩
    cases op with
    | push =>
      rw [perform,Runs.read_iff,Runs.write_iff] at h
      cases h
      exact .push
    | suspend d =>
      obtain ⟨_,resumed⟩ := (pause_exists (s := s) (t := t) (v := .scalar d)).mp ⟨fuel,h⟩
      exact .wait resumed
    | waitLength x =>
      rw [perform,Runs.read_iff,Runs.write_iff] at h
      obtain ⟨_,resumed⟩ := (pause_exists (s := (ModuleAsync.pushResult s (.text x)).2)
        (v := (ModuleAsync.pushResult s (.text x)).1) (t := t)).mp ⟨fuel,h⟩
      exact .length resumed
  · intro h
    cases h with
    | push => exact ⟨0,.read (.write .done)⟩
    | wait resumed => exact pause_exists.mpr ⟨_,resumed⟩
    | length resumed =>
      obtain ⟨fuel,run⟩ := pause_exists.mpr ⟨_,resumed⟩
      exact ⟨fuel,.read (.write run)⟩

abbrev Actions := Flow.Series.Finite.Trace expansion perform

theorem actions_iff : Actions s xs t ↔ ModuleJobs.Actions s xs t := by
  induction xs generalizing s with
  | nil =>
    rw [Actions,Flow.Series.Finite.nil]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons op xs ih =>
    rw [Actions,stable.cons]
    constructor
    · rintro ⟨_,head,tail⟩; exact .cons (action_iff.mp head) (ih.mp tail)
    · intro h
      cases h with
      | cons head tail => exact ⟨_,action_iff.mpr head,ih.mpr tail⟩

theorem append : Actions s (xs ++ ys) t ↔ ∃ mid, Actions s xs mid ∧ Actions mid ys t :=
  stable.append

end JsProof.Test262.ModuleJobsComposition
