import JModelYieldDelivery

/-!
Request preparation chooses a bypass, a source failure or a delegation. The VM records the request identity and returns the exact updated store in every case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)
open YieldDelegate (Memory Launch Observation Delivery Next Requested Entry Instruction)
open Flow.Linear (Code effect)

abbrev VM := Task Memory
abbrev sys := system YieldDelegate.host

variable {s t : Memory} {l : Launch} {obs : Observation} {n : Next}

def record (l : Launch) (events : List Event) (code : Code Memory Response) : VM Observation :=
  (localCode code).bind fun r => .done ⟨l.iterator,l.request,r,events⟩

theorem record_iff {events : List Event} {code : Code Memory Response} :
    Runs sys (record l events code) s obs t ↔
      ∃ pair, effect code s = some pair ∧ YieldDelegate.note l events pair = (obs,t) := by
  rw [record,Runs.bind_iff]
  constructor
  · rintro ⟨r,_,seen,last⟩
    cases last
    exact ⟨_,local_iff.mp seen,rfl⟩
  · rintro ⟨⟨r,u⟩,ok,eq⟩
    cases eq
    exact ⟨_,_,local_iff.mpr ok,.done⟩

def launch (l : Launch) : VM Observation :=
  match l.plan with
  | .bypass reply => record l [] (settle l.iterator reply)
  | .failedSource e => record l [] (release l.iterator (.abrupt e))
  | .delegate start p =>
    .write start ((transact p).bind fun r => record l r.events (release l.iterator r.outcome))

theorem delivery_iff : Runs sys (launch l) s obs t ↔ Delivery s l (obs,t) := by
  constructor
  · intro run
    unfold launch at run
    cases plan : l.plan with
    | bypass =>
      rw [plan,record_iff,settle,Flow.Linear.action] at run
      obtain ⟨_,h,e⟩ := run
      cases h
      rw [← e]
      exact .bypass plan
    | failedSource e =>
      rw [plan,record_iff] at run
      obtain ⟨_,done,eq⟩ := run
      rw [← eq]
      apply Delivery.failed plan
      rw [← release_eq]
      exact done
    | «delegate» start p =>
      rw [plan,Runs.write_iff,Runs.bind_iff] at run
      obtain ⟨r,_,body,recorded⟩ := run
      obtain ⟨trace,rfl⟩ := transact_iff.mp body
      obtain ⟨_,done,eq⟩ := record_iff.mp recorded
      rw [← eq]
      apply Delivery.delegated plan trace
      rw [← release_eq]
      exact done
  · intro d
    cases d with
    | bypass plan =>
      rw [launch,plan,record_iff,settle,Flow.Linear.action]
      exact ⟨_,rfl,rfl⟩
    | failed plan done =>
      rw [launch,plan,record_iff]
      rw [← release_eq] at done
      exact ⟨_,done,rfl⟩
    | delegated plan trace done =>
      rw [launch,plan,Runs.write_iff,Runs.bind_iff]
      rw [← release_eq] at done
      exact ⟨_,_,transact_iff.mpr ⟨trace,rfl⟩,record_iff.mpr ⟨_,done,rfl⟩⟩

def request (n : Next) : VM Observation :=
  .read fun s => match n.prepare s with
    | some l => launch l
    | none => .blocked "invalid request"

theorem request_iff : Runs sys (request n) s obs t ↔ Requested s n (obs,t) := by
  rw [request,Runs.read_iff]
  constructor
  · cases prep : n.prepare s with
    | none => intro h; cases h
    | some => exact fun h => ⟨_,prep,delivery_iff.mp h⟩
  · rintro ⟨_,prep,done⟩
    rw [prep]
    exact delivery_iff.mpr done

end JsProof.JSCert.Registered.Delegation
