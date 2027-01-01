import FlowTypedCallbackTrace

/-! Each logged invocation is justified by an execution of its body,
including the heap before and after, even for the terminating step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Typed
open Profile (Store)
open Objects.ArrayCallback (Event Progress Control Trail Transition nextStep)
open Objects.TypedArrays.Callback (Traversal)
open Observation (exit record)
variable {S F : Type}

variable {body : Entry.Body S F} {fn : F} {q : Method S} {read : Read S}
  {h u : Store S} {p : Progress} {pos : Nat} {out : Trail S}
  {call : Objects.ArrayCallback.Invocation} {event : Event} {v : Val} {result : Objects.Completion Control}

theorem issued (applied : q.loop.present h p pos v = some (result,u))
    (named : (q.event p pos v).call = some call) :
    ∃ reply, q.hooks.invoke h call = some reply := by
  change q.loop.callFor p pos v = some call at named
  rw [Objects.ArrayCallback.Loop.present,named] at applied
  obtain ⟨reply,ok,_⟩ := Objects.Assign.bind_some_iff.mp applied
  exact ⟨reply,ok⟩

theorem called (ran : Traversal q h p pos out) (seen : event ∈ out.events)
    (named : event.call = some call) : ∃ prior reply, q.hooks.invoke prior call = some reply := by
  induction ran with
  | done => cases seen
  | stop _ _ hit _ =>
    rw [List.mem_singleton.mp seen] at named
    exact ⟨_,issued hit named⟩
  | more _ _ hit _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | rest
    · exact ⟨_,issued hit named⟩
    · exact ih rest

theorem Trace.called (ran : Trace body fn read q h out) (ok : Supports body fn read q)
    (seen : event ∈ out.events) (named : event.call = some call) :
    ∃ prior answer t, q.hooks.invoke prior call = some (answer,t) ∧
      VM.Trace Linear.expansion (VM.start (body fn call) prior) (VM.start (.done answer) t) := by
  obtain ⟨prior,⟨answer,t⟩,hit⟩ := Typed.called ((trace_iff ok).mp ran) seen named
  exact ⟨prior,answer,t,hit,Linear.trace_iff.mpr ((ok.function _ _).trans hit)⟩

end JsProof.Flow.Callback.Typed
