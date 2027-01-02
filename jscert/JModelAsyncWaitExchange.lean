import JModelAsyncWaitMail
import JModelAsyncWaitOrigin

/-!
Completion requires an actual worker departure and a drained mailbox.
Every legal prefix has a completing extension. This does not assert
that an arbitrary scheduler eventually chooses one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitExchange
open Test262 Test262.AtomicAgent
open Values (Text)
open AsyncWaitMail (walk walk_iff)
open Flow.Linear (Code machine insist)
variable {S : Type} {checks messages : List Text} {post : Option Notice}
  {es : List AtomicAgent.Event} {s : Mail}

def finish (checks : List Text) : Code Mail Unit :=
  .read fun s => insist s.observed <| insist s.left <|
    insist (decide (s.buffered = [])) <| insist (decide (s.received = checks)) (.done ())

theorem finish_iff :
    Flow.Runs machine (finish checks) s () s ↔ Finished s ∧ s.received = checks := by
  rw [finish,Flow.Runs.read_iff,AsyncWaitInput.guard_iff,AsyncWaitInput.guard_iff,
    AsyncWaitInput.guard_iff,AsyncWaitInput.guard_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun ⟨seen,left,empty,received,_⟩ => ⟨⟨seen,left,empty⟩,received⟩,
    fun ⟨h,received⟩ => ⟨h.seen,h.exited,h.drained,received,.done⟩⟩

structure Completed (messages checks : List Text) (es : List AtomicAgent.Event) (s : Mail) : Prop where
  trace : Flow.Runs machine (walk es) (initial messages) () s
  reports : Flow.Runs machine (finish checks) s () s

theorem received (ok : Completed messages checks es s) :
    messages = checks ∧ s.received = checks ∧ sent es = checks := by
  have ran := walk_iff.mp ok.trace
  obtain ⟨done,seen⟩ := finish_iff.mp ok.reports
  have eq := (received_all ran done).symm.trans seen
  exact ⟨eq,seen,(published ran done).trans eq⟩

theorem extend (prefixRun : Flow.Runs machine (walk es) (initial messages) () s) :
    ∃ more t, Flow.Runs machine (walk more) s () t ∧ Completed messages messages (es ++ more) t := by
  have steps := walk_iff.mp prefixRun
  obtain ⟨more,t,tail,done,same⟩ := progress steps
  exact ⟨more,t,walk_iff.mpr tail,walk_iff.mpr (steps.append tail),finish_iff.mpr ⟨done,same⟩⟩

theorem complete_iff : (∃ xs u, Completed messages checks xs u) ↔ messages = checks := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact (received ok).1
  · rintro rfl
    obtain ⟨_,_,_,done⟩ := extend (walk_iff.mpr (Steps.done (s := initial messages)))
    exact ⟨_,_,done⟩

def ending (caller key : Nat) : Option Notice → Code (AtomicNotify.State S) Unit
  | none => .done ()
  | some n => (AsyncWaitWake.dispatch caller key n.limit.count).bind fun count =>
      insist (decide (count = n.expected)) (.done ())

theorem ending_iff {caller key : Nat} {w : AtomicNotify.State S} (free : w.waiting key = []) :
    (∃ t, Flow.Runs machine (ending caller key post) w () t) ↔ CorrectNotice post := by
  rw [← notice_iff]
  cases post with
  | none => exact ⟨fun _ => rfl,fun _ => ⟨w,.done⟩⟩
  | some n =>
    rw [validNotice,decide_eq_true_eq]
    have zero : (AtomicNotify.notify caller key n.limit.count w).1 = 0 :=
      (AtomicNotify.vacant caller key n.limit.count w free).1
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨count,u,ran,test⟩ := Flow.Runs.bind_iff.mp h
      rw [AsyncWaitWake.dispatch_iff.mp ran] at zero
      exact (of_decide_eq_true (AsyncWaitInput.guard_iff.mp test).1).symm.trans zero
    · intro h
      exact ⟨_,Flow.Runs.bind_iff.mpr ⟨_,_,AsyncWaitWake.dispatch_iff.mpr rfl,
        AsyncWaitInput.guard_iff.mpr ⟨decide_eq_true (zero.trans h.symm),.done⟩⟩⟩

def FinalNotice (post : Option Notice) :=
  ∃ t, Flow.Runs machine (ending AsyncWaitOrigin.caller AsyncWaitOrigin.key post)
    AsyncWaitOrigin.initial () t

theorem notice : FinalNotice post ↔ CorrectNotice post := ending_iff AsyncWaitOrigin.vacant

end JsProof.JSCert.Registered.AsyncWaitExchange
