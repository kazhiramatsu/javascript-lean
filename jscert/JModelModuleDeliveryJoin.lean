import JModelModuleLogic
import JModelModuleStep
import Test262ModuleDeliveryQueue

/-!
Each native promise on the single-dependency arm is settled before
its matching job can run. An empty frontier skips the join entirely.
Use only internal subscriptions for these two reactions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeliveryJoin

attribute [local congr] ModuleLogic.transition
open Test262 ModuleDelivery.Queue
open ModuleStep (Models changeState step)
abbrev Store := ModuleDelivery.Queue.State
abbrev Work (W Q R : Type) := Flow.Plan (Store × W) Q R Unit

variable {W Q R : Type} {sys : Flow.System (Store × W) Q R}

def publish (i : Nat) (job : Job) (v : Async.Value := .scalar .undef) : Work W Q R :=
  (changeState (fun s => settle s i v)).bind fun _ => changeState (fun s => next s job v)

theorem publish_iff (i : Nat) (job : Job) (v : Async.Value) :
    Models sys (publish i job v) (fun s => settle s i v >>= fun s => next s job v) :=
  Models.next step step

def join (dependency : Bool) : Work W Q R :=
  if !dependency then .done () else
    (changeState (fun s => attach s 0 [3])).bind fun _ =>
    (changeState (fun s => subscribe s .internal 4 .resolve)).bind fun _ =>
    (publish 3 (.element 0)).bind fun _ =>
    publish 4 .resolve (.object 1)

theorem join_iff (dependency : Bool) :
    Models sys (join dependency) (fun s => joined s dependency) := by
  cases dependency with
  | false => exact ModuleStep.idle
  | true =>
    intro s t a b
    rw [join,show (!true) = false from rfl, ite_eq_right (by decide)]
    rw [Models.next (step (f := fun s => attach s 0 [3]))
        (Models.next (step (f := fun s => subscribe s .internal 4 .resolve))
          (Models.next (publish_iff 3 (.element 0) (.scalar .undef))
            (publish_iff 4 .resolve (.object 1))))]
    simp only [joined, Bool.not_true, Bool.false_eq_true, ite_false,ModuleLogic.assoc]

end JsProof.JSCert.Registered.DeliveryJoin
