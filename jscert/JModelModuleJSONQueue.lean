import JModelModuleLogic
import FlowLinear
import Test262ModuleJSONJobs

/-!
The namespace job consumes the evaluated module before the handler
runs. A second phase accepts the handler's Boolean result and reports
that exact value. No other reaction may be dropped by either dequeue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONQueue

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleJSON
open ModuleImportSpace (Engine Reaction Report dequeue result namespaceValue)
open ModuleDynamic (returned)
open Flow.Linear (machine)
open Flow (Runs)

variable {m t : Engine} {ok : Bool} {v : Async.Outcome} {r : Report}

abbrev Command := Flow.Linear.Code Engine

def update (f : Engine → Option Engine) : Command Unit :=
  .action (fun s => (f s).map fun u => ((),u)) "invalid import capability"

theorem update_iff {f} : Runs machine (update f) m () t ↔ f m = some t := by
  rw [update,Runs.action_iff]
  cases f m <;> simp

def take (op : Reaction) : Command Async.Outcome :=
  .action (fun q => dequeue q op) "missing or extra namespace job"

def receive (op : Reaction) (expected : Async.Outcome) : Command Unit :=
  (take op).bind fun got => if got = expected then .done () else .blocked "wrong reaction input"

theorem receive_iff {op} :
    Runs machine (receive op v) m () t ↔ dequeue m op = some (v,t) := by
  rw [receive,Runs.bind_iff]
  constructor
  · rintro ⟨got,s,read,expected⟩
    split at expected
    next h => cases expected; cases h; exact Runs.action_iff.mp read
    next => cases expected
  · intro h
    exact ⟨v,t,Runs.action_iff.mpr h,by rw [ite_eq_left rfl]; exact .done⟩

def activate : Command Unit :=
  (update fun q => q.alloc.alloc.subscribe 0 .publish).bind fun _ =>
  (update fun q => q.alloc.subscribe 1 .consume).bind fun _ =>
  (update fun q => q.alloc.subscribe 2 .notify).bind fun _ =>
  (update fun q => q.settle 0 returned).bind fun _ =>
  (receive .publish returned).bind fun _ =>
  (update fun q => q.settle 1 namespaceValue).bind fun _ =>
  receive .consume namespaceValue

theorem reached_iff : Runs machine activate {} () t ↔ reach = some t := by
  rw [Flow.Linear.runs_iff]
  change some ((),_) = some ((),t) ↔ some _ = some t
  simp

def report (ok : Bool) : Command Async.Outcome :=
  (update fun q => q.settle 2 (result ok)).bind fun _ =>
  (take .notify).bind fun reply =>
  (update fun q => q.settle 3 returned).bind fun _ => .done reply

theorem report_iff :
    Runs machine (report ok) m v t ↔ notify m ok = some ⟨v,t⟩ := by
  rw [report,Runs.bind_iff,notify]
  constructor
  · rintro ⟨_,q,first,rest⟩
    obtain ⟨reply,u,next,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,after,third,done⟩ := Runs.bind_iff.mp last
    cases done
    exact Objects.Assign.bind_some_iff.mpr ⟨q,update_iff.mp first,
      Objects.Assign.bind_some_iff.mpr ⟨(_,u),Runs.action_iff.mp next,
        Objects.Assign.bind_some_iff.mpr ⟨_,update_iff.mp third,rfl⟩⟩⟩
  · intro h
    obtain ⟨q,first,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨reply,u⟩,next,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨after,third,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact ⟨(),q,update_iff.mpr first,Runs.bind_iff.mpr ⟨_,u,Runs.action_iff.mpr next,
      Runs.bind_iff.mpr ⟨(),_,update_iff.mpr third,.done⟩⟩⟩

def Sent (ok : Bool) (r : Report) :=
  ∃ q, Runs machine activate {} () q ∧ Runs machine (report ok) q r.notice r.state

theorem sent_iff : Sent ok r ↔ settled ok = some r := by
  cases r
  simp only [Sent,reached_iff,report_iff,settled]
  exact Objects.Assign.bind_some_iff.symm

theorem all_settled (h : Sent ok r) : Reported ok r := by
  obtain ⟨other,ran,known⟩ := reported ok
  cases Option.some.inj (ran.symm.trans (sent_iff.mp h))
  exact known

end JsProof.JSCert.Registered.ModuleJSONQueue
