import FlowClassInheritedPrefix

/-! Identify any callback by position in the observation list. If it
    throws, the suffix is empty and its exit heap is the caller's heap.
    In particular a later assertion observes all its earlier mutations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile.Terminal
open Objects.ArrayCallback

variable {S : Type} {q : Objects.ArrayCallback.Loop S} {h : Store S}
  {s : Progress} {i : Nat} {out : Trail S} {before after : List Event}
  {event : Event} {call : Call}

def Ends (step : Tick S) (after : List Event) (out : Trail S) : Prop :=
  ∀ result, nextStep step.result = .finish result →
    after = [] ∧ out.result = result ∧ out.heap = step.heap

theorem stopped {step : Tick S} {res} (stop : nextStep step.result = .finish res) :
    Ends step [] ⟨res,step.heap,[step.event]⟩ := by
  intro result done
  rw [stop] at done
  cases done
  exact ⟨rfl,rfl,rfl⟩

theorem locate (visits : Visits q h s i out) (split : out.events = before ++ event :: after) :
    ∃ t u j step, Earlier q h s i before t u j ∧ j < q.length ∧
      Observed q t u j step ∧ step.event = event ∧ Ends step after out := by
  induction visits generalizing before with
  | done =>
    cases before <;> cases split
  | stop inside hit endAt =>
    cases before with
    | nil =>
      cases split
      exact ⟨_,_,_,_,.nil,inside,observed hit,rfl,stopped endAt⟩
    | cons _ tail =>
      cases tail <;> cases split
  | more inside hit moved _ ih =>
    cases before with
    | nil =>
      cases split
      refine ⟨_,_,_,_,.nil,inside,observed hit,rfl,?_⟩
      intro result done
      rw [moved] at done
      cases done
    | cons _ rest =>
      obtain ⟨_,_,_,step,path,valid,obs,eq,final⟩ := ih (before := rest) (List.cons.inj split).2
      rw [← (List.cons.inj split).1]
      exact ⟨_,_,_,step,.cons inside (observed hit) moved path,valid,obs,eq,final⟩

theorem interrupt (visits : Visits q h s i out) (split : out.events = before ++ event :: after)
    (called : event.call = some call) :
    ∃ t u j step x prior res next,
      Earlier q h s i before t u j ∧ j < q.length ∧ Observed q t u j step ∧
      step.event = event ∧ q.probe t event.index = some (.normal (some x),prior) ∧
      q.callFor u event.index x = some call ∧ q.ops.invoke prior call = some (res,next) ∧
      (∀ log, VM.Trace (machine q.ops).expand (VM.start (.send call) ⟨prior,log⟩)
        (VM.start (.done (Observation.exit id res)) ⟨next,log⟩)) ∧
      ((∀ v, res ≠ .normal v) → after = [] ∧ out.result = res ∧ out.heap = next) := by
  obtain ⟨t,u,j,step,path,inside,hit,rfl,last⟩ := locate visits split
  obtain ⟨x,prior,⟨res,next⟩,got,planned,invoked,bind⟩ := actual_invocation hit.1 called
  refine ⟨_,_,_,_,_,_,_,_,path,inside,hit,rfl,got,planned,invoked,?_,?_⟩
  · intro log
    exact VM.execution_iff.mpr ((Flat.invoke call log).forward _ invoked)
  · intro abrupt
    cases res with
    | normal v => exact False.elim (abrupt v rfl)
    | throwValue e =>
      have both : (Objects.Completion.throwValue e,next) = (step.result,step.heap) :=
        Option.some.inj bind
      obtain ⟨status,heap⟩ := Prod.mk.inj both
      rw [heap]
      exact last _ (by rw [← status]; rfl)
    | typeError =>
      have both : (Objects.Completion.typeError,next) = (step.result,step.heap) :=
        Option.some.inj bind
      obtain ⟨status,heap⟩ := Prod.mk.inj both
      rw [heap]
      exact last _ (by rw [← status]; rfl)

end JsProof.Flow.Callback.Profile.Terminal
