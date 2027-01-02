import JModelAsyncWaitSchedule
import JModelAsyncWaitExposed

/-!
The initiating job installs its listener, writes the increment and
notifies before any task can consume the timer. The emitted event
suffix, rather than a prescribed signal list, drives promise delivery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitLaunch
open Test262 Test262.AsyncAtomicDeadline
open AsyncAtomicImmediate (reserved Ledger)
open AsyncAtomicNotify (WaitState add)
open Flow.Linear (machine Code insist)
open Objects.Assign (bind_some_iff)
variable {S : Type} {p : AsyncAtomicDeadline.Program} {s : WaitState S}
  {caller key : Nat} {little : Bool} {start : Checkpoint S}

def limits (p : AsyncAtomicDeadline.Program) : Code Unit Unit :=
  insist (admits p.deadline) (insist (decide (0 < p.count ∧ p.count ≤ 2^53)) (.done ()))

theorem limits_iff : Flow.Runs machine (limits p) () () () ↔ Supported p := by
  rw [limits,AsyncWaitInput.guard_iff,AsyncWaitInput.guard_iff,
    Flow.Runs.done_iff,← support_iff,Program.allowed,Bool.and_eq_true]
  exact ⟨fun ⟨x,y,_⟩ => ⟨x,y⟩,fun ⟨x,y⟩ => ⟨x,y,rfl,rfl⟩⟩

def modify (little : Bool) : Code Objects.DataViews.Bytes Unit :=
  .read fun before =>
    .write (increment.commit (AtomicImmediate.area layout little) before) (.done ())

def Started (p : AsyncAtomicDeadline.Program) (caller key : Nat) (little : Bool)
    (s : WaitState S) (start : Checkpoint S) :=
  Flow.Runs machine (limits p) () () () ∧
  ∃ waiting first,
    Flow.Runs machine (AsyncWaitWake.enroll caller key exposed.capability 1) s () waiting ∧
    Flow.Runs machine AsyncWaitFeed.listeners reserved () first ∧
    Flow.Runs machine (modify little) Objects.DataViews.zeros () start.bytes ∧
    Flow.Runs machine (AsyncWaitWake.dispatch caller key (AtomicNotify.normalize (.ofNat p.count)))
      waiting start.returned start.now.waiters ∧
    Flow.Runs machine (AsyncWaitResolve.route (start.now.waiters.events.drop s.events.length))
      first () start.now.ledger ∧ start.now.calls = []

theorem started_iff :
    Started p caller key little s start ↔ launch p caller key little s = some start := by
  rw [Started,limits_iff,← support_iff,launch]
  cases allowed : p.allowed with
  | false => exact ⟨fun h => (by cases h.1),fun h => (by cases h)⟩
  | true =>
    let queued := add caller key exposed.capability s
    let pair := AtomicNotify.notify caller key (AtomicNotify.normalize (.ofNat p.count)) queued
    change (true = true ∧ _) ↔
      ((AsyncAtomicImmediate.listen reserved).bind fun first =>
        (AsyncAtomicNotify.deliver first (pair.2.events.drop s.events.length)).bind fun sent =>
        some (Checkpoint.mk pair.1 (written little) ⟨pair.2,sent,[]⟩)) = some start
    constructor
    · rintro ⟨_,u,first,enrolled,listen,write,fired,deliver,empty⟩
      have en : queued = u := AsyncWaitWake.enrolled.mp enrolled
      subst u
      have notif : pair = (start.returned,start.now.waiters) := AsyncWaitWake.dispatch_iff.mp fired
      have changed : written little = start.bytes := Option.some.inj (Flow.Linear.store_iff.mp write)
      refine bind_some_iff.mpr ⟨first,AsyncWaitFeed.listeners_iff.mp listen,?_⟩
      rw [notif]
      refine bind_some_iff.mpr ⟨start.now.ledger,AsyncWaitResolve.route_iff.mp deliver,?_⟩
      rw [changed,← empty]
    · intro h
      obtain ⟨first,listen,more⟩ := bind_some_iff.mp h
      obtain ⟨ledger,deliver,done⟩ := bind_some_iff.mp more
      cases done
      exact ⟨rfl,queued,first,AsyncWaitWake.enrolled.mpr rfl,AsyncWaitFeed.listeners_iff.mpr listen,
        .read (.write .done),AsyncWaitWake.dispatch_iff.mpr rfl,AsyncWaitResolve.route_iff.mpr deliver,
        rfl⟩

end JsProof.JSCert.Registered.AsyncWaitLaunch
