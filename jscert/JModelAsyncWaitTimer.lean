import JModelAsyncWaitFast
import Test262AsyncAtomicExpiry

/-!
One call converts the delay, allocates the promise and result,
registers the waiter, then awaits it. Only a fresh matching resolve
event may settle and resume the suspended computation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitTimer
open Test262 Test262.AsyncAtomicExpiry
open AsyncAtomicNotify (Exposed)
open AsyncAtomicAgent (present message)
open Flow.Linear (Code machine fetch effect insist)
open Values (Text)
variable {S : Type} {s t : Thread S} {caller key : Nat} {arg : Arg}
  {obj : Exposed} {text : Text}

def start (caller key : Nat) (a : Arg) : Code (Thread S) Exposed :=
  .read fun s =>
    fetch (Objects.Strings.toNumber ops s.realm a.input) fun
      | (.normal n,h) =>
        insist (decide (n = .ofNat 1)) <|
          fetch (effect (AsyncWaitExposed.fresh prototypes s.ledger.fresh) h) fun (value,heap) =>
            fetch (effect (AsyncWaitWake.enroll caller key value.capability 1) s.slots)
              fun (_,waiting) =>
                fetch (s.ledger.alloc.subscribe value.capability .resume) fun ledger =>
                  .write ⟨heap,ledger,waiting⟩ (.done value)
      | _ => .blocked "conversion did not return a number"

theorem pending (h : AsyncAtomicExpiry.Pending caller key s arg obj t) :
    Flow.Runs machine (start caller key arg) s obj t := by
  have allocated := Flow.Linear.runs_iff.mp (AsyncWaitExposed.fresh_iff.mpr h.fresh)
  have enrolled : Flow.Runs machine (AsyncWaitWake.enroll caller key obj.capability 1)
      s.slots () t.slots := by
    rw [AsyncWaitWake.enrolled,h.sameId]
    exact h.registered.symm
  rw [start,Flow.Runs.read_iff]
  refine AsyncWaitInput.fetch_iff.mpr ⟨_,h.converted,?_⟩
  exact AsyncWaitInput.guard_iff.mpr ⟨decide_eq_true rfl,
    AsyncWaitInput.fetch_iff.mpr ⟨_,allocated,AsyncWaitInput.fetch_iff.mpr
      ⟨_,Flow.Linear.runs_iff.mp enrolled,AsyncWaitInput.fetch_iff.mpr
        ⟨_,h.observed,.write .done⟩⟩⟩⟩

def finish (caller key id : Nat) : Code (Thread S) Text :=
  .read fun s => fetch (fire caller key id s.slots) fun slots =>
    match slots.events.drop s.slots.events.length with
    | [.resolve k result] =>
      insist (decide (k = id)) <|
        fetch (s.ledger.settle k (message result)) fun queued =>
          fetch (present queued result) fun ledger =>
            .write ⟨s.realm,ledger,slots⟩ (.done result)
    | _ => .blocked "missing timeout resolution"

def wait (caller key : Nat) (a : Arg) : Code (Thread S) Text :=
  (start caller key a).bind fun x => finish caller key x.capability

theorem run (h : Round caller key s arg t) :
    Flow.Runs machine (wait caller key arg) s expired t := by
  obtain ⟨x,u,_,began,fired,done,settled,_,resumed,heap⟩ := h.path
  have only : t.slots.events.drop u.slots.events.length = [signal x.capability] := by
    rw [done.output,began.registered]
    exact List.drop_left
  refine Flow.Runs.bind_iff.mpr ⟨x,u,pending began,Flow.Runs.read_iff.mpr ?_⟩
  refine AsyncWaitInput.fetch_iff.mpr ⟨_,fired,?_⟩
  rw [only]
  refine AsyncWaitInput.guard_iff.mpr ⟨decide_eq_true rfl,
    AsyncWaitInput.fetch_iff.mpr ⟨_,settled,AsyncWaitInput.fetch_iff.mpr ⟨_,resumed,?_⟩⟩⟩
  rw [← heap]
  exact .write .done

theorem wait_iff (live : Valid s key) :
    Flow.Runs machine (wait caller key arg) s text t ↔ text = expired ∧ Round caller key s arg t := by
  constructor
  · intro ran
    obtain ⟨_,legal,_⟩ := round live caller arg
    obtain ⟨rfl,rfl⟩ := (AsyncWaitData.unique (run legal)).mp ran
    exact ⟨rfl,legal⟩
  · rintro ⟨rfl,legal⟩
    exact run legal

theorem cannot_steal {id old : Nat} (free : s.slots.waiting key = []) (different : old ≠ id) :
    ¬ Flow.Runs machine (finish caller key old)
        {s with slots := AsyncAtomicNotify.add caller key id s.slots} text t := by
  intro h
  rw [finish,Flow.Runs.read_iff,AsyncWaitInput.fetch_iff] at h
  obtain ⟨_,fired,ran⟩ := h
  cases Option.some.inj ((stale free caller different).symm.trans fired)
  rw [List.drop_length] at ran
  cases ran

end JsProof.JSCert.Registered.AsyncWaitTimer
