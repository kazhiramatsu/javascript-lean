import FlowResizeAttemptDeliver

/-! The first request chooses its environment from the actual resize
branch. The second inherits those assignments, and starts from the
resulting heap. Both invocations are part of one VM trace. -/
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
variable {S : Type} {p : Batch.Program (Request × IteratorAttempt.Assignments) S Request}
  {out next : Trail S} {grow : Trail S → Request} {start : Batch.World S}

def together (p : Batch.Program (Request × IteratorAttempt.Assignments) S Request)
    (shrink : Request) (grow : Trail S → Request) :
    Batch.Code S Request (IteratorAttempt.Assignments × Trail S × Trail S) :=
  match shrink.writes with
  | none => .blocked "missing shrink assignments"
  | some initial => (deliver p shrink initial).bind fun first =>
    match (grow first).writes with
    | some _ => .blocked "unexpected grow assignments"
    | none => (deliver p (grow first) initial).bind fun second => .done (initial,first,second)

def Pair (p : Batch.Program (Request × IteratorAttempt.Assignments) S Request)
    (shrink : Request) (grow : Trail S → Request) (env : IteratorAttempt.Assignments)
    (out next : Trail S) :=
  ∀ start, Flow.VM.Trace p.system.expand
    (Flow.VM.start (together p shrink grow) start)
    (Flow.VM.start (.done (env,out,next)) start)

theorem together_iff :
    Runs p.system (together p q grow) start (env,out,next) start ↔
      q.writes = some env ∧ Batch.Accepted p (q,env) out ∧
      (grow out).writes = none ∧ Batch.Accepted p (grow out,env) next := by
  rw [together]
  cases first : q.writes with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | some initial =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨z,t,one,tail⟩
      obtain ⟨ok,rfl⟩ := deliver_iff.mp one
      cases second : (grow z).writes <;> rw [second] at tail
      · obtain ⟨w,s,two,finish⟩ := Runs.bind_iff.mp tail
        obtain ⟨checked,rfl⟩ := deliver_iff.mp two
        cases finish
        exact ⟨rfl,ok,second,checked⟩
      · cases tail
    · rintro ⟨eq,one,second,two⟩
      cases eq
      refine ⟨_,_,deliver_iff.mpr ⟨one,rfl⟩,?_⟩
      rw [second]
      exact Runs.bind_iff.mpr ⟨_,_,deliver_iff.mpr ⟨two,rfl⟩,.done⟩

theorem pair_iff :
    Pair p q grow env out next ↔
      q.writes = some env ∧ Batch.Accepted p (q,env) out ∧
      (grow out).writes = none ∧ Batch.Accepted p (grow out,env) next := by
  constructor
  · intro h
    exact together_iff.mp (Flow.VM.execution_iff.mp (h ((),⟨p.start (q,env),[]⟩)))
  · intro h start
    exact Flow.VM.execution_iff.mpr (together_iff.mpr h)

end JsProof.Test262.ResizeAttempts
