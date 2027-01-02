import JModelAsyncWaitReport
import Test262AsyncAtomicNotify

/-!
Only an equal value with an infinite timeout can enter this queue.
An accepted subscription cannot also return an immediate response.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitPending
open Test262 Test262.AsyncAtomicNotify
open AtomicImmediate (Query Environment fmt compared)
open Flow.Linear (Code machine insist)
variable {env : Environment} {q : Query} {qs : List Query} {w : Nat}

def suspend (env : Environment) (q : Query) : Code Nat Unit :=
  (AsyncWaitInput.prepare env q).bind fun (n,_,d) =>
    .read fun word => match d with
      | .infinity => insist (decide (compared env.layout n = (fmt env.layout).interpret word))
          (.done ())
      | _ => .blocked "not an indefinite subscription"

theorem suspend_iff :
    Flow.Runs machine (suspend env q) 0 () w ↔ Waits env q ∧ 0 = w := by
  rw [suspend,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨n,log,d⟩,u,before,after⟩
    obtain ⟨valid,integer,time,rfl⟩ := AsyncWaitInput.prepared.mp before
    have run := Flow.Runs.read_iff.mp after
    cases d with
    | infinity =>
      obtain ⟨test,done⟩ := AsyncWaitInput.guard_iff.mp run
      exact ⟨⟨valid,n,log,integer,time,of_decide_eq_true test⟩,(Flow.Runs.done_iff.mp done).2⟩
    | _ => cases run
  · rintro ⟨⟨valid,n,log,integer,time,equal⟩,rfl⟩
    exact ⟨(n,log,.infinity),0,AsyncWaitInput.prepared.mpr ⟨valid,integer,time,rfl⟩,
      .read (AsyncWaitInput.guard_iff.mpr ⟨decide_eq_true equal,.done⟩)⟩

def Pending (env : Environment) (qs : List Query) :=
  Flow.Runs machine (Flow.Series.compile (suspend env) qs) 0 () 0

theorem pending_iff : Pending env qs ↔ ∀ q ∈ qs, Waits env q :=
  (AsyncWaitChecks.every (P := Waits env) (fun _ _ => suspend_iff)).trans (and_iff_left rfl)

theorem exclusive (ok : Pending env qs) (member : q ∈ qs) {r : AtomicImmediate.Response} :
    ¬ Flow.Runs machine (AsyncWaitInput.read env q) 0 r w := by
  intro h
  have pending := (pending_iff.mp ok q member).pending
  rw [AtomicImmediate.respond_iff.mpr (AsyncWaitInput.read_iff.mp h).1] at pending
  cases pending

end JsProof.JSCert.Registered.AsyncWaitPending
