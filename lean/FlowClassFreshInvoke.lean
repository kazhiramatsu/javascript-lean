import FlowClassFreshPost

/-! Tie the selected closure, receiver and arguments to the actual call.
    In particular a missing brand ends the call at the state reached
    by evaluating the arguments, not the state before selection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {q : Fresh.Call} {s t : World} {out : Objects.Completion V}

def invokeFrom (d : Fresh.Dispatch) (p : Fresh.Post) : AnswerStep :=
  (call d.closure d.receiver d.args).bind (post p)

def invoke (q : Fresh.Call) : AnswerStep :=
  (select q).bind fun d => invokeFrom d q.post

theorem invocation_iff :
    Runs machine (invoke q) s out t ↔ Invoked q s (out,t) := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨d,_,chosen,entered⟩
    obtain ⟨read,rfl⟩ := select_iff.mp chosen
    obtain ⟨v,u,called,last⟩ := Runs.bind_iff.mp entered
    exact ⟨d,(v,u),read,(call_iff _ _ _).mp called,
      fun _ tag => (call_access tag).mp called,(post_iff _ _).mp last⟩
  · rintro ⟨d,⟨v,u⟩,read,called,_,last⟩
    exact ⟨d,d.state,select_iff.mpr ⟨read,rfl⟩,
      Runs.bind_iff.mpr ⟨v,u,(call_iff _ _ _).mpr called,(post_iff _ _).mpr last⟩⟩

theorem invoked_iff {result : Answer V} :
    Invoked q s result ↔ q.invoke s = some result := by
  refine ⟨?_,Fresh.invoked⟩
  rintro ⟨d,_,read,called,_,last⟩
  rw [Call.invoke,selected_iff.mp read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [called]; exact last

theorem invoke_iff (q : Fresh.Call) : Implements machine (invoke q) q.invoke := by
  intro s out t
  exact invocation_iff.trans invoked_iff

theorem missing_brand {d : Fresh.Dispatch} {a : Access} {request : Fresh.Request}
    (tag : d.closure.item.body = .access a)
    (name : Prepared a d.closure.ctx d.receiver d.args request)
    (missing : findSlot d.state.heap request.address = none) (p : Fresh.Post) :
    Runs machine (invokeFrom d p) d.state .typeError d.state := by
  refine Runs.bind_iff.mpr ⟨.typeError,d.state,(call_access tag).mpr ?_,.done⟩
  exact (access_iff (enter := enterPublic)).mp (wrong_brand name missing)

theorem selected_error {d : Fresh.Dispatch} {a : Access} {request : Fresh.Request}
    (selects : Selected q s d) (tag : d.closure.item.body = .access a)
    (name : Prepared a d.closure.ctx d.receiver d.args request)
    (missing : findSlot d.state.heap request.address = none) :
    Runs machine (invoke q) s .typeError d.state :=
  Runs.bind_iff.mpr ⟨d,d.state,select_iff.mpr ⟨selects,rfl⟩,missing_brand tag name missing _⟩

end JsProof.Test262.Classes.FreshFlow
