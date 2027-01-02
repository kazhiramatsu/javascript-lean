import FlowResizeAttemptBody

/-! Return the exact trail of a successful callback request after
checking it. Caller scratch state is restored. The caller may build
the next request from the returned heap, including allocations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open Flow.Linear.Pair (left right left_then right_then)
variable {S : Type} {p : Batch.Program (Request × IteratorAttempt.Assignments) S Request}
  {start stop : Batch.World S} {out : Trail S}

def deliver (p : Batch.Program (Request × IteratorAttempt.Assignments) S Request)
    (q : Request) (env : IteratorAttempt.Assignments) : Batch.Code S Request (Trail S) :=
  .read fun old => .write ((),⟨p.start (q,env),[]⟩) <|
    (right (p.call (q,env))).bind fun reply => .read fun current =>
      let trail := Objects.ArrayCallback.Trail.mk reply current.2.heap current.2.log.reverse
      (left (p.check (q,env) trail)).bind fun _ => .write old (.done trail)

theorem deliver_iff :
    Runs p.system (deliver p q env) start out stop ↔ Batch.Accepted p (q,env) out ∧ start = stop := by
  rw [deliver,Runs.read_iff,Runs.write_iff,right_then]
  constructor
  · rintro ⟨reply,now,ran,more⟩
    obtain ⟨⟨⟩,⟨⟩,ok,last⟩ := left_then.mp (Runs.read_iff.mp more)
    cases Runs.write_iff.mp last
    refine ⟨⟨Flow.VM.execution_iff.mpr ?_,Flow.Linear.trace_iff.mpr ok⟩,rfl⟩
    dsimp only
    rw [List.reverse_reverse]
    exact ran
  · rintro ⟨⟨ran,ok⟩,rfl⟩
    refine ⟨out.result,_,Flow.VM.execution_iff.mp ran,.read (left_then.mpr
      ⟨(),(),?_,?_⟩)⟩
    · dsimp only
      rw [List.reverse_reverse]
      exact Flow.Linear.trace_iff.mp ok
    · dsimp only
      rw [List.reverse_reverse]
      exact .write .done

end JsProof.Test262.ResizeAttempts
