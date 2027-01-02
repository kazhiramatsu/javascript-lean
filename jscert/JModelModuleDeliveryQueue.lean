import JModelModuleLogic
import JModelModuleDeliveryJoin
import FlowLinear

/-!
Thread the observed method through each public subscription, preserving
the internal join and the restore point. The same computation with a
property call instead of the saved intrinsic exhibits both interceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeliveryQueue

attribute [local congr] ModuleLogic.transition
open Test262 ModuleDelivery.Queue
open ModuleStep (Models changeState step)
open DeliveryJoin (Store Work publish publish_iff join_iff)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : Flow.System (Store × W) Q R}

def initial (watch : Bool) : Store :=
  ⟨({} : Async.State Job).alloc.alloc.alloc.alloc.alloc,watch,0⟩

def schedule (via : Method) (dep : Bool) : Work W Q R :=
  (changeState (fun s => subscribe s via 0 .compare)).bind fun _ =>
  (changeState (fun s => subscribe s via 1 .done)).bind fun _ =>
  (changeState (fun s => subscribe s .internal 2 .link)).bind fun _ =>
  (publish 2 .link).bind fun _ =>
  (DeliveryJoin.join dep).bind fun _ =>
  (publish 0 .compare (.object 0)).bind fun _ =>
  (changeState (fun s => some {s with installed := false})).bind fun _ =>
  publish 1 .done

def perform (via : Method) (dep : Bool) (s : Store) : Option Store := do
  let s ← subscribe s via 0 .compare
  let s ← subscribe s via 1 .done
  let s ← subscribe s .internal 2 .link
  let s ← next (← settle s 2) .link
  let s ← joined s dep
  let s ← next (← settle s 0 (.object 0)) .compare (.object 0)
  let s := {s with installed := false}
  next (← settle s 1) .done

theorem schedule_iff (via dep) : Models sys (schedule via dep) (perform via dep) := by
  intro s t a b
  rw [schedule,Models.next (step (f := fun s => subscribe s via 0 .compare))
    (Models.next (step (f := fun s => subscribe s via 1 .done))
    (Models.next (step (f := fun s => subscribe s .internal 2 .link))
    (Models.next (publish_iff 2 .link (.scalar .undef))
    (Models.next (join_iff dep)
    (Models.next (publish_iff 0 .compare (.object 0))
    (Models.next (step (f := fun s : Store => some {s with installed := false}))
      (publish_iff 1 .done (.scalar .undef))))))))]
  simp only [perform,ModuleLogic.assoc]
  rfl

def finish (s : Store) : Option (Nat × Bool) := do
  guard (s.promises.queue.isEmpty && s.promises.unhandled.isEmpty)
  return (s.calls,s.installed)

def Report (watch dep : Bool) (via : Method) (count : Nat) (installed : Bool) :=
  ∃ t, Flow.Runs machine (schedule via dep) (initial watch,()) () (t,()) ∧
    finish t = some (count,installed)

theorem report_iff {watch dep via n live} : Report watch dep via n live ↔
    protocol watch dep via = some (n,live) := by
  have eq : protocol watch dep via = (perform via dep (initial watch) >>= finish) := by
    rw [protocol,perform,initial]
    repeat' first | rfl | rw [ModuleLogic.assoc] | apply ModuleLogic.transition rfl; intro
  rw [Report,eq]
  refine Iff.trans ?_ Objects.Assign.bind_some_iff.symm
  apply exists_congr
  intro t
  rw [schedule_iff,and_iff_left rfl]

def Chained (watch dep : Bool) :=
  Report watch dep (if watch then .saved else .property) 0 false

theorem chained_iff {watch dep} : Chained watch dep ↔
    ModuleDelivery.Queue.run watch dep = some (0,false) := report_iff

theorem intercepted (dep : Bool) :
    Report true dep .saved 0 false ∧ Report true dep .property 2 false :=
  ⟨chained_iff.mpr (quiet true dep),report_iff.mpr (distinguishes dep)⟩

end JsProof.JSCert.Registered.DeliveryQueue
