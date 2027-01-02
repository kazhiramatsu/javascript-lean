import JModelAsyncWaitData
import Test262AsyncAtomicFast

/-!
A worker that awaits an immediate text result still creates a resume
job. A direct publication runs without the suspension, keeping the
ledger unchanged. The last step settles the handler itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitSend
open Test262 Test262.AsyncAtomicFast
open AsyncAtomicAgent (Ledger unit read present)
open SourceQueue (update update_iff)
open AsyncWaitEnroll (step_iff)
open Flow.Linear (Code machine)
open Values (Text)
variable {s t : Ledger} {item : Sent} {items : List Sent} {texts : List Text}

def before : Sent → Code Ledger Unit
  | ⟨false,_⟩ => .done ()
  | ⟨true,reply⟩ =>
    (update fun s => read s true reply.answer.string []).bind fun _ =>
      update fun s => present s reply.answer.string

theorem projected (valid : BeforeSend s item t) : Flow.Runs machine (before item) s () t := by
  cases valid with
  | direct => exact .done
  | waited suspend _ _ _ resume => exact step_iff.mpr ⟨_,update_iff.mpr suspend,update_iff.mpr resume⟩

theorem before_iff (active : Active s) :
    Flow.Runs machine (before item) s () t ↔ BeforeSend s item t := by
  obtain ⟨u,ok,_⟩ := next active item
  exact ⟨fun h => by cases ((AsyncWaitData.unique (projected ok)).mp h).2; exact ok,projected⟩

def send : List Sent → Code Ledger (List Text)
  | [] => (update fun s => s.settle 0 unit).bind fun _ => .done []
  | x :: more => (before x).bind fun _ =>
      (send more).bind fun tail => .done (x.text :: tail)

theorem publishing (h : Worker s items texts t) :
    Flow.Runs machine (send items) s texts t := by
  induction h with
  | done settled => exact step_iff.mpr ⟨_,update_iff.mpr settled,.done⟩
  | send step _ ih =>
    exact step_iff.mpr ⟨_,projected step,Flow.Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩

theorem send_iff (active : Active s) :
    Flow.Runs machine (send items) s texts t ↔ Worker s items texts t := by
  constructor
  · intro ran
    obtain ⟨u,run,_⟩ := worker_total active items
    obtain ⟨rfl,rfl⟩ := (AsyncWaitData.unique (publishing run)).mp ran
    exact run
  · exact publishing

theorem finished (ran : Flow.Runs machine (send items) newlyStarted texts t) :
    texts = messages items ∧ Left t (1 + suspensions items) :=
  ((send_iff started).mp ran).ordered

end JsProof.JSCert.Registered.AsyncWaitSend
