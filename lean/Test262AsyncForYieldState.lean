import Test262AsyncForYieldMachine

/-!
The store at the first observer is linked to either the suspended
assignment or the normal end of the iteration. The resumptive action
has the exact reference and iterator stack saved by locate.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Async (bind_some)
open AsyncForWrite (Input)
open Destructuring (State Sequence bind_normal_iff sequence_iff)
open Destructuring.Yielding (Pause locate continueWith returning Closed)
open Destructuring.Yielding (unwind unwind_iff)

variable {strict : Bool} {p : Program} {x : Input} {first : First}
  {call : Invocation} {last : Last} {obs : Summary} {id : Nat}

theorem located {pause : Pause} (h : beginHead strict p x = some first)
    (stop : first.pause = some pause) :
    p.yields = true ∧
    (locate strict 24 p.loop.target x.value []).run x.data = some (.ok pause,first.data) := by
  unfold beginHead at h
  cases active : p.yields <;> rw [active] at h
  · obtain ⟨⟨r,d⟩,_,h⟩ := bind_some h
    cases r <;> cases h
    cases stop
  · obtain ⟨⟨r,d⟩,seen,h⟩ := bind_some h
    cases r <;> cases h
    cases stop
    exact ⟨rfl,seen⟩

theorem finished (h : beginHead strict p x = some first) (endOfLoop : first.pause = none) :
    p.yields = false ∧ AsyncForWrite.Applied strict false p.base x (.ok ()) first.data := by
  unfold beginHead at h
  cases active : p.yields <;> rw [active] at h
  · obtain ⟨⟨r,d⟩,seen,h⟩ := bind_some h
    cases r <;> cases h
    exact ⟨rfl,AsyncForWrite.applied_iff.mp seen⟩
  · obtain ⟨⟨r,d⟩,_,h⟩ := bind_some h
    cases r <;> cases h
    cases endOfLoop

theorem invoked (h : invoke p first id = some call) :
    call.first = first ∧ call.id = id ∧
    Sequence (check first.done) first.data p.first call.before := by
  unfold invoke at h
  obtain ⟨⟨r,d⟩,seen,h⟩ := bind_some h
  cases r <;> cases h
  exact ⟨rfl,rfl,sequence_iff.mp seen⟩

theorem resumed {v} (h : resumeNext strict p call v = some last) :
    last.call = call ∧ ∃ pause, call.first.pause = some pause ∧
    (afterNext strict p pause v).run call.before = some (last.result,last.data) ∧
    ((last.route = .exhausted ∧ last.result = .ok ()) ∨
       (last.route = .closing ∧ ∃ e, last.result = .error e)) := by
  unfold resumeNext at h
  cases found : call.first.pause <;> rw [found] at h
  · cases h
  · rename_i pause
    obtain ⟨⟨r,d⟩,seen,h⟩ := bind_some h
    cases r with
    | ok u =>
      cases u
      cases h
      exact ⟨rfl,pause,rfl,seen,.inl ⟨rfl,rfl⟩⟩
    | error e =>
      cases h
      exact ⟨rfl,pause,rfl,seen,.inr ⟨rfl,e,rfl⟩⟩

theorem normal_next {v} (h : resumeNext strict p call v = some last)
    (ok : last.result = .ok ()) :
    last.route = .exhausted ∧ ∃ pause assigned endBody,
      call.first.pause = some pause ∧
      (continueWith strict pause v).run call.before = some (.ok (),assigned) ∧
      Sequence (Destructuring.Write.observe false) assigned p.loop.body endBody ∧
      (Destructuring.test false (.bump "iterCount")).run endBody =
        some (.ok (),last.data) := by
  obtain ⟨_,pause,found,action,which⟩ := resumed h
  rw [ok] at action
  unfold afterNext at action
  obtain ⟨_,_,step,action⟩ := bind_normal_iff.mp action
  obtain ⟨_,_,body,increment⟩ := bind_normal_iff.mp action
  rcases which with route | ⟨_,e,early⟩
  · exact ⟨route.1,pause,_,_,found,step,sequence_iff.mp body,increment⟩
  · cases ok.symm.trans early

theorem returned (h : resumeReturn call = some last) : last.call = call ∧
    match call.first.pause with
    | none => last.route = .completed ∧ last.result = .ok () ∧ last.data = call.before
    | some pause => last.route = .closing ∧
        Closed pause.active call.before (.ok ()) last.data last.result := by
  unfold resumeReturn at h
  cases found : call.first.pause <;> rw [found] at h
  · cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i pause
    obtain ⟨⟨r,d⟩,seen,h⟩ := bind_some h
    cases r with
    | ok v =>
      cases v <;> cases h
      exact ⟨rfl,rfl,(Destructuring.Yielding.returning_iff.mp seen).1⟩
    | error e =>
      cases h
      unfold returning at seen
      cases closed : (unwind pause.active (.ok ())).run call.before with
      | none => rw [Destructuring.unknown_bind closed] at seen; cases seen
      | some pair =>
        obtain ⟨result,after⟩ := pair
        cases result with
        | ok =>
          rw [Destructuring.normal_bind closed] at seen
          cases seen
        | error =>
          rw [Destructuring.abrupt_bind closed] at seen
          cases seen
          exact ⟨rfl,rfl,unwind_iff.mp closed⟩

def Observed (p : Program) (last : Last) (final : State) : Prop :=
  match last.result,p.second with
  | .ok (),.success xs => Sequence (check true) last.data xs final
  | .error e,.rejects _ xs kind =>
    AsyncForBinding.fault e = some kind ∧
    ∃ before, Sequence (Destructuring.Write.observe false) last.data xs before ∧
      (Destructuring.checked true).run before = some (.ok (),final)
  | _,_ => False

theorem inspected (h : inspect p last = some obs) :
    obs.last = last ∧ Observed p last obs.final := by
  unfold inspect at h
  unfold Observed
  cases r : last.result <;> rw [r] at h <;> cases listener : p.second <;> rw [listener] at h
  · cases h
  · rename_i e message xs kind
    obtain ⟨⟨result,d⟩,checked,h⟩ := bind_some h
    cases result <;> cases h
    obtain ⟨_,_,body,seen⟩ := bind_normal_iff.mp checked
    by_cases eq : AsyncForBinding.fault e = some kind
    · rw [decide_eq_true eq] at seen
      exact ⟨rfl,eq,_,sequence_iff.mp body,seen⟩
    · rw [decide_eq_false eq] at seen; cases seen
  · obtain ⟨⟨result,d⟩,checked,h⟩ := bind_some h
    cases result <;> cases h
    exact ⟨rfl,sequence_iff.mp checked⟩
  · cases h

end JsProof.Test262.AsyncForYield
