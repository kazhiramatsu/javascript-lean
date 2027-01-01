import FlowBufferAttemptRequest
import FlowLinearGuard

/-!
Read the intrinsic in the method realm before compiling receiver
cases. The extensibility assertion probes the actual function object.
Exception class and ordered callback history are separate checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferAttemptComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear BufferAttempt
open DataViewFlow (Trace)
variable {op : Operation} {a : Argument} {b : Slots} {c : Case} {result : Report}
  {xs ys : List Case} {p : BufferAttempt.Program} {results : List Report} {strict : Bool}


def resolve (op : Operation) : Code (Heap Unit) (Objects.Completion Objects.Value) :=
  Flow.OrdinaryAccess.get (fun _ _ _ => .done .typeError) 0 (methodKey op) (.object 0) 1

theorem resolved (op : Operation) :
    Trace (resolve op) (methodHeap op) (.normal (.object 1)) (methodHeap op) := by
  have dispatch : Flow.OrdinaryAccess.Dispatches machine (fun _ _ _ => .done .typeError) inert :=
    fun _ _ _ => Flow.Effect.Implements.done _
  rw [Trace,Flow.VM.execution_iff]
  exact (Flow.OrdinaryAccess.get_iff dispatch 0 (methodKey op) (.object 0) 1).mpr
    (Objects.get_iff.mp (intrinsic op).1)

def method (p : BufferAttempt.Program) : Code (Heap Unit) Unit :=
  (resolve p.op).bind fun
    | .normal (.object id) =>
      match p.test with
      | .extensible => .read fun h =>
        fetch (Integrity.ordinary.extensible h id) fun
          | (.normal true,t) => .write t (.done ())
          | _ => .blocked "expected extensible method"
      | _ => .done ()
    | _ => .blocked "expected a method object"

theorem method_ready (p : BufferAttempt.Program) :
    Trace (method p) (methodHeap p.op) () (methodHeap p.op) := by
  rw [Trace,trace_iff,method,Flow.Linear.sequence,trace_iff.mp (resolved p.op)]
  cases p.test <;> rfl

def trial (op : Operation) (c : Case) : Code Unit Report :=
  Sample.retain (attemptPlan op c.slots c.argument) fun r =>
    Flow.Linear.require (r.phase.status = c.expected)
      (Flow.Linear.require (r.trace = c.log) (.done ()))

theorem trial_iff : Sample.Seen (trial op c) result ↔ Matched op c result := by
  rw [trial,Sample.retain_iff,attempted,Sample.Seen,Flow.VM.execution_iff,require_iff,
    require_iff,and_iff_left Flow.Runs.done]
  exact ⟨fun ⟨ran,status,events⟩ => ⟨ran,status,events⟩,fun ok => ⟨ok.ran,ok.exception,ok.effects⟩⟩

def batch (op : Operation) := Flow.Events.compile (trial op)

theorem append : Sample.Seen (batch op (xs ++ ys)) results ↔
    ∃ a b, Sample.Seen (batch op xs) a ∧ Sample.Seen (batch op ys) b ∧ results = a ++ b :=
  Sample.append

theorem batch_iff : Sample.Seen (batch op xs) results ↔ Reported op xs results := by
  induction xs generalizing results with
  | nil =>
    rw [batch,Sample.nil]
    exact ⟨fun eq => eq.symm ▸ Reported.nil,fun ran => by cases ran;rfl⟩
  | cons c cs ih =>
    rw [batch,Sample.cons]
    constructor
    · rintro ⟨a,tail,first,last,rfl⟩
      exact .cons (trial_iff.mp first) (ih.mp last)
    · intro ok
      cases ok with
      | cons first last => exact ⟨_,_,trial_iff.mpr first,ih.mpr last,rfl⟩

def program (p : BufferAttempt.Program) : Code Unit (List Report) :=
  (isolate (methodHeap p.op) (method p)).bind fun _ => batch p.op p.calls

theorem program_iff (mode : Bool) : Sample.Seen (program p) results ↔ Runs mode p results := by
  rw [Sample.Seen,Query.trace,program,Query.bind,Query.run,trace_iff.mp (method_ready p)]
  have info := intrinsic p.op
  constructor
  · intro done;exact ⟨info.1,fun _ => info.2.1,batch_iff.mp (Query.trace.mpr done)⟩
  · intro ok;exact Query.trace.mp (batch_iff.mpr ok.calls)

end JsProof.Test262.BufferAttemptComposition
