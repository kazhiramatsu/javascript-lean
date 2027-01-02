import JModelAsyncWaitCount

/-!
A zero removal count and the script's expected SameValue assertion
are separate obligations. Thus a live waiter cannot masquerade as a
successful boundary check when that waiter would actually be removed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitVacant
open Test262 Test262.AtomicNotify
open Values (Number)
open Flow.Linear (Code machine insist)
open AsyncWaitInput (guard_iff)
variable {S : Type} {s t : AtomicNotify.State S} {caller key : Nat}
  {p : Probe} {ps : List Probe}

def probe (caller key : Nat) (p : Probe) : Code (AtomicNotify.State S) Unit :=
  (AsyncWaitCount.argument p.argument).bind fun (c,_) =>
    (AsyncWaitWake.dispatch caller key c).bind fun n =>
      insist (decide (n = 0)) <|
        insist (Harness.same (.number (.ofNat n)) (.number (.ofNat p.expected))) (.done ())

theorem probe_iff :
    Flow.Runs machine (probe caller key p) s () t ↔
      ∃ c log, convert p.argument = some (c,log) ∧ notify caller key c s = (0,t) ∧
        Number.ofNat 0 = Number.ofNat p.expected := by
  rw [probe,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨c,log⟩,u,read,rest⟩
    obtain ⟨conv,rfl⟩ := AsyncWaitCount.argument_iff.mp read
    obtain ⟨n,v,dispatched,check⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨zero,last⟩ := guard_iff.mp check
    obtain ⟨same,done⟩ := guard_iff.mp last
    cases of_decide_eq_true zero
    cases (Flow.Runs.done_iff.mp done).2
    exact ⟨c,log,conv,AsyncWaitWake.dispatch_iff.mp dispatched,
      Values.Datum.number.inj ((Harness.same_iff _ _).mp same)⟩
  · rintro ⟨c,log,conv,notified,same⟩
    exact ⟨(c,log),s,AsyncWaitCount.argument_iff.mpr ⟨conv,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨0,t,AsyncWaitWake.dispatch_iff.mpr notified,guard_iff.mpr ⟨rfl,guard_iff.mpr
        ⟨(Harness.same_iff _ _).mpr (congrArg Values.Datum.number same),.done⟩⟩⟩⟩

def loop (caller key : Nat) (ps : List Probe) : Code (AtomicNotify.State S) Unit :=
  Flow.Series.compile (probe caller key) ps

theorem loop_iff : Flow.Runs machine (loop caller key ps) s () t ↔
    Trace caller key s ps t := by
  induction ps generalizing s with
  | nil =>
    rw [loop,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun h => by cases h; rfl⟩
  | cons p ps ih =>
    rw [loop,Flow.Series.cons]
    constructor
    · rintro ⟨u,ran,rest⟩
      obtain ⟨_,_,conv,zero,eq⟩ := probe_iff.mp ran
      exact .cons conv zero eq (ih.mp rest)
    · intro h
      cases h with
      | cons conv zero eq tail => exact ⟨_,probe_iff.mpr ⟨_,_,conv,zero,eq⟩,ih.mpr tail⟩

theorem checks (ran : Flow.Runs machine (loop caller key ps) s () t) :
    ∀ x ∈ ps, Probe.Checked x := by
  replace ran := loop_iff.mp ran
  induction ran with
  | nil => intro _ h; cases h
  | cons conv _ expect _ ih =>
    intro q inList
    cases inList with
    | head => exact ⟨_,_,conv,expect⟩
    | tail _ rest => exact ih q rest

theorem retained {c : Count} (free : s.waiting key = []) (fired : notify caller key c s = (0,t)) :
    t.extra = s.extra ∧ t.events = s.events ∧ ∀ k, t.waiting k = s.waiting k := by
  have post := vacant caller key c s free
  rw [fired] at post
  exact post.2

theorem frame (free : s.waiting key = []) (ran : Flow.Runs machine (loop caller key ps) s () t) :
    t.extra = s.extra ∧ t.events = s.events ∧ ∀ k, t.waiting k = s.waiting k := by
  replace ran := loop_iff.mp ran
  induction ran with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons _ fired _ _ ih =>
    obtain ⟨extra,events,queues⟩ := retained free fired
    obtain ⟨x,y,z⟩ := ih ((queues _).trans free)
    exact ⟨x.trans extra,y.trans events,fun k => (z k).trans (queues k)⟩

end JsProof.JSCert.Registered.AsyncWaitVacant
