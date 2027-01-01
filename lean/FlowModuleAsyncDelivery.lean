import FlowModuleAsyncWait
import FlowLinearObserve
import Test262ModuleAsync

/-! An actual pending module capability is settled once. Only the queue
can deliver its notification. Check host reports independently from
this channel and from the absence of unhandled rejections. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def release : Command :=
  .read fun s =>
    match s.engine.lookup 0 with
    | some (.pending [.moduleDone]) => insist s.delivered.isEmpty (settle 0 normal)
    | _ => .blocked "module capability not pending"

variable {s t u : World}

theorem released :
    store release s = some t ↔ s.engine.lookup 0 = some (.pending [.moduleDone]) ∧
      s.delivered = [] ∧ ModuleAsync.settle s 0 normal = some t := by
  rw [release,store_read]
  constructor
  · intro h
    split at h
    next slot =>
      refine ⟨slot,?_,?_⟩
      · cases list : s.delivered with
        | nil => rfl
        | cons => rw [list] at h; cases h
      · cases list : s.delivered with
        | nil =>
          rw [list] at h
          exact (settle_eq _ _ _).symm.trans h
        | cons => rw [list] at h; cases h
    next => cases h
  · rintro ⟨slot,empty,ok⟩
    rw [slot,empty]; exact (settle_eq ..).trans ok

theorem queued (run : store release s = some t) :
    t.engine.queue = s.engine.queue ++ [(.moduleDone,normal)] := by
  obtain ⟨slot,_,settled⟩ := released.mp run
  unfold ModuleAsync.settle at settled
  rw [Async.State.settle_pending slot normal rfl] at settled
  cases settled; rfl

def checks : List (World → Bool) :=
  [fun w => w.engine.queue.isEmpty,fun w => w.engine.unhandled.isEmpty,
   fun w => decide (w.delivered = [normal]),fun w => decide (w.reports = [false]),
   fun w => decide (w.failures = 0)]

theorem checks_iff (s : World) : checks.all (· s) = true ↔ ModuleAsync.Accepted s := by
  rw [← ModuleAsync.accepted_iff]
  simp only [checks,List.all_cons,List.all_nil,Bool.and_true,ModuleAsync.accepted,Bool.and_assoc]

def finish (fuel : Nat) : Command :=
  release.bind fun _ => (pump fuel).bind fun
    | none => Flow.Linear.observe checks (.done ())
    | some _ => .blocked "stray await"

def Delivery (s t : World) :=
  ∃ n, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (finish n) s)
    (Flow.VM.start (.done ()) t)

theorem finish_iff (n : Nat) :
    store (finish n) s = some t ↔
      ∃ u, store release s = some u ∧ ModuleAsync.pump n u = some (none,t) ∧
        ModuleAsync.Accepted t := by
  rw [finish,store_then]
  constructor
  · intro h
    obtain ⟨u,started,h⟩ := Objects.Assign.bind_some_iff.mp h
    rw [store_bind,pump_eq] at h
    obtain ⟨⟨_|r,v⟩,jobs,last⟩ := Objects.Assign.bind_some_iff.mp h
    · obtain ⟨ok,done⟩ := Flow.Linear.observe_iff.mp (Flow.Linear.store_iff.mpr last)
      cases done
      exact ⟨u,started,jobs,(checks_iff _).mp ok⟩
    · cases last
  · rintro ⟨u,started,jobs,ok⟩
    rw [started]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,pump_eq,jobs]
    exact Flow.Linear.store_iff.mp (Flow.Linear.observe_iff.mpr ⟨(checks_iff _).mpr ok,.done⟩)

theorem delivery_iff :
    Delivery s t ↔ ModuleAsync.Delivered s t ∧ ModuleAsync.Accepted t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨u,hit,jobs,ok⟩ := (finish_iff n).mp (Flow.Linear.store_trace.mp run)
    obtain ⟨slot,fresh,done⟩ := released.mp hit
    exact ⟨⟨slot,fresh,u,done,queued hit,ModuleAsync.pump_sound jobs⟩,ok⟩
  · rintro ⟨⟨slot,fresh,u,done,_,steps⟩,ok⟩
    obtain ⟨n,ran⟩ := steps.equivalent
    exact ⟨n,Flow.Linear.store_trace.mpr ((finish_iff n).mpr
      ⟨u,released.mpr ⟨slot,fresh,done⟩,ran n (Nat.le_refl _),ok⟩)⟩

end JsProof.Test262.ModuleAsyncComposition
