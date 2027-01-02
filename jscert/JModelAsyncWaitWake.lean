import JModelAsyncWaitEnroll

/-!
Use FIFO selection at the given key. Return the removal count while
preserving the event prefix, unrelated queues and the caller's state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitWake
open Test262 Test262.AtomicNotify
open AsyncAtomicNotify (Woken add addAll wake notify_all)
open Flow.Linear (machine Code)
open AsyncWaitEnroll (step_iff)
variable {S : Type} {caller key j n count : Nat} {c : Count} {s t : AtomicNotify.State S}

def dispatch (caller key : Nat) (c : Count) : Code (AtomicNotify.State S) Nat :=
  .read fun s =>
    let chosen := select c (s.waiting key)
    let remaining := {s with waiting := fun k => if k = key then chosen.kept else s.waiting k}
    .write remaining (.read fun u =>
      .write {u with events := u.events ++ chosen.removed.map (AtomicNotify.dispatch caller)}
        (.done chosen.removed.length))

theorem dispatch_iff :
    Flow.Runs machine (dispatch caller key c) s count t ↔ notify caller key c s = (count,t) := by
  rw [Flow.Linear.runs_iff]
  exact ⟨Option.some.inj,congrArg some⟩

theorem selected (ran : Flow.Runs machine (dispatch caller key c) s count t) :
    ∃ sent, sent ++ t.waiting key = s.waiting key ∧ sent.length = count ∧
      count = c.used (s.waiting key).length ∧
      t.events = s.events ++ sent.map (AtomicNotify.dispatch caller) ∧
      t.extra = s.extra ∧ ∀ k, k ≠ key → t.waiting k = s.waiting k := by
  have good := notified caller key c s
  rw [dispatch_iff.mp ran] at good
  exact good

def enroll (caller key j : Nat) : Nat → Code (AtomicNotify.State S) Unit
  | 0 => .done ()
  | n+1 => .read fun s => .write (add caller key j s) (enroll caller key (j+2) n)

theorem enrolled : Flow.Runs machine (enroll caller key j n) s () t ↔ addAll caller key j s n = t := by
  induction n generalizing s j with
  | zero => rw [enroll,Flow.Runs.done_iff,and_iff_right rfl,addAll]
  | succ n ih => rw [enroll,Flow.Runs.read_iff,Flow.Runs.write_iff,ih,addAll]

def all (caller key j n : Nat) : Code (AtomicNotify.State S) Nat :=
  (enroll caller key j n).bind fun _ => dispatch caller key .unlimited

theorem all_iff :
    Flow.Runs machine (all caller key j n) s count t ↔ wake caller key j n s = (count,t) := by
  rw [all,step_iff]
  exact ⟨fun ⟨_,before,ran⟩ => by cases enrolled.mp before; exact dispatch_iff.mp ran,
    fun done => ⟨_,enrolled.mpr rfl,dispatch_iff.mpr done⟩⟩

theorem released (clear : s.waiting key = [])
    (ran : Flow.Runs machine (all caller key j n) s count t) :
    count = n ∧ Woken s t key j n ∧ t.events.drop s.events.length = AsyncAtomicNotify.signals j n := by
  have post := notify_all caller key j n s clear
  rw [all_iff.mp ran] at post
  exact ⟨post.1,post.2,by rw [post.2.delivered,List.drop_left]⟩

end JsProof.JSCert.Registered.AsyncWaitWake
