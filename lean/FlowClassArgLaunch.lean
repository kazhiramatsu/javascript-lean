import FlowClassArgBody
import FlowClassSlotCapture

/-! A suspended invocation contains a fully initialized frame and
    cannot proceed without the resume operation. Body mode is chosen later. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults.DefaultMapFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Focus Code Move frame focus chain step step_iff)

open ArgumentScripts.MapFlow (capture capture_bind)

def initial : Launch → Frame
  | .immediate m | .suspended m => m

def launch (p : Program) : Code Launch :=
  (capture (prelude p)).bind fun m =>
  .done (if p.target.deferred then .suspended m else .immediate m)

theorem launch_iff {p : Program} (safe : p.safe = true) {l t} :
    Runs machine (launch p) DescriptorScripts.fresh l t ↔
      Started p l ∧ (initial l).heap = t := by
  rw [launch,capture_bind]
  constructor
  · rintro ⟨m,entered,done⟩
    have ready := (prelude_iff safe).mp entered
    cases D : p.target.deferred <;> rw [D] at done <;> cases done
    · exact ⟨.immediate ready D,rfl⟩
    · exact ⟨.suspended ready D,rfl⟩
  · rintro ⟨started,rfl⟩
    cases started with
    | immediate entry f => exact ⟨_,(prelude_iff safe).mpr entry,by rw [f]; exact .done⟩
    | suspended entry f => exact ⟨_,(prelude_iff safe).mpr entry,by rw [f]; exact .done⟩

def resume (l : Launch) (next : Bool) : Code Frame :=
  match l,next with
  | .immediate m,false | .suspended m,true => .done m
  | _,_ => .blocked "invocation or resume mismatch"

theorem resume_iff {l next m t} :
    Runs machine (resume l next) (initial l).heap m t ↔
    deliver l next = some m ∧ m.heap = t := by
  cases l <;> cases next <;> constructor
  all_goals first
    | intro run; cases run <;> exact ⟨rfl,rfl⟩
    | rintro ⟨eq,rfl⟩ <;> cases eq <;> exact .done

def beginCall (p : Program) : Code Frame :=
  (launch p).bind fun l => resume l p.resume

theorem begin_iff {p : Program} (safe : p.safe = true) {m t} :
    Runs machine (beginCall p) DescriptorScripts.fresh m t ↔
      (∃ l, Started p l ∧ deliver l p.resume = some m) ∧ m.heap = t := by
  rw [beginCall,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨l,h,began,next⟩
    obtain ⟨started,rfl⟩ := (launch_iff safe).mp began
    obtain ⟨given,eq⟩ := resume_iff.mp next
    exact ⟨⟨l,started,given⟩,eq⟩
  · rintro ⟨⟨l,started,given⟩,eq⟩
    exact ⟨l,_,(launch_iff safe).mpr ⟨started,rfl⟩,resume_iff.mpr ⟨given,eq⟩⟩

end JsProof.Test262.ArgumentDefaults.DefaultMapFlow
