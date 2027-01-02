import FlowErrorOptionProbe
import FlowSeries
import Test262ErrorCauseRun

/-!
Use the input heap's allocation cursor when a cause object is supplied.
An omitted option differs from an empty object, and both differ from an
own property whose value is explicitly undefined. All tasks share the
heap, including the source array and the post-deletion descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCauseComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCause (V Access causeKey hidden)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (Choice Task Store)
open ErrorIdentity (Ready Target)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff put put_iff)
open GlobalVisibility (ascii)
variable {h t : Store} {i : ObjectId} {v : V} {k : Key} {s : Text}
  {kind : ErrorIdentity.Kind} {obj : Objects.Object} {q : Choice} {m : Option Text}

variable {op : ErrorCause.Operation} {u : Store} {job : Task} {xs ys : List Task}

def argument : ErrorCause.Operation → Code Store Choice
  | .message | .noOptions => .done .omitted
  | .cause msg => (place false (ErrorCause.causeObject msg)).bind fun j =>
    .done (.supplied (.object j))
  | .explicit => .done (.supplied .undef)
  | .empty => .done .empty

theorem argument_trace (op : ErrorCause.Operation) (w : Store) :
    Trace (argument op) w (op.choice w) (op.input w) := by
  cases op with
  | cause => exact bind_iff.mpr ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩
  | _ => exact done_iff.mpr ⟨rfl,rfl⟩

def verify (source i : ObjectId) (msg : Text) : ErrorCause.Operation → Code Store Unit
  | .message => probe i (ascii "message") (text msg)
  | .cause _ => probe i (ascii "cause") (.object source)
  | .noOptions | .empty => slot i causeKey none
  | .explicit => (slot i causeKey (some (hidden .undef))).bind fun _ =>
    check (read noGetters i causeKey 1) .undef

theorem verified_result (seen : op.verified h t i s u) :
    Trace (verify h.nodes.length i s op) t () u := by
  cases op with
  | message => exact probed seen
  | cause => exact probed seen.2
  | noOptions | empty => obtain ⟨rfl,node⟩ := seen; exact slot_iff.mpr ⟨node,rfl⟩
  | explicit =>
    obtain ⟨rfl,node,found⟩ := seen
    exact then_iff.mpr ⟨_,slot_iff.mpr ⟨node,rfl⟩,check_iff.mpr (read_iff.mpr found)⟩

def execute (x : Task) : Code Store Unit := .read fun w =>
  (argument x.operation).bind fun choice =>
  (build x.kind (some x.message) choice).bind fun id =>
  verify w.nodes.length id x.message x.operation

theorem executed (done : job.Step h t) : Trace (execute job) h () t := by
  obtain ⟨_,_,_,made,seen,_⟩ := done
  rw [Trace,trace_iff,execute,effect,← trace_iff]
  exact bind_iff.mpr ⟨_,_,argument_trace ..,bind_iff.mpr
    ⟨_,_,built made.run,verified_result seen⟩⟩

theorem execute_iff (ok : Ready h) (args : ErrorCause.Supplied h job.kind)
    (allowed : Objects.Strings.allowed job.message = true) :
    Trace (execute job) h () t ↔
      job.Step h t ∧ Ready t ∧ ErrorCause.Extension h t := by
  constructor
  · intro path
    obtain ⟨_,done,ready,ext⟩ := job.step ok args allowed
    cases (unique path (executed done)).2
    exact ⟨done,ready,ext⟩
  · exact fun run => executed run.1

def run (xs : List Task) : Code Store Unit := Flow.Series.compile execute xs

theorem append : Trace (run (xs ++ ys)) h () t ↔
    ∃ mid, Trace (run xs) h () mid ∧ Trace (run ys) mid () t := Flow.Series.trace_append

theorem sequence_trace (done : ErrorCause.Sequence h xs t) : Trace (run xs) h () t := by
  induction done with
  | nil => exact done_iff.mpr ⟨rfl,rfl⟩
  | cons first _ ih => exact then_iff.mpr ⟨_,executed first,ih⟩

theorem run_iff (ok : Ready h)
    (allowed : ∀ x ∈ xs, ErrorCause.Supplied h x.kind ∧ Objects.Strings.allowed x.message = true) :
    Trace (run xs) h () t ↔
      ErrorCause.Sequence h xs t ∧ Ready t ∧ ErrorCause.Extension h t := by
  constructor
  · intro path
    obtain ⟨_,done,ready,ext⟩ := ErrorCause.run ok xs allowed
    cases (unique path (sequence_trace done)).2
    exact ⟨done,ready,ext⟩
  · exact fun series => sequence_trace series.1

end JsProof.Test262.ErrorCauseComposition
