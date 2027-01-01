import FlowBufferSliceSequence
import FlowLinearObserve

/-!
Property tests read the holder. Borrowed calls stop at the slot
or brand checks. Regular calls project the complete trial heap and
receipts, with the exact terminal bytes separately reconstructible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSliceComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSlice
open BufferSpeciesComposition (Memory Bytes transfer transfer_iff projected projected_iff)
open DataViewFlow (Trace)
variable {p : BufferSlice.Program} {h t u : Slice.Store} {bytes after : Bytes}
  {s strict : Bool} {n : Nat} {w : Window} {trial : Trial} {hit : Hit} {results : Record}
  {xs ys : List Trial} {log : List Hit}


def method (s : Bool) : Code (Heap Unit) Unit :=
  (Flow.OrdinaryAccess.get (fun _ _ _ => .done .typeError)
      (holder s) sliceKey (.object (holder s)) 2).bind fun
    | .normal (.object id) => .read fun h =>
      fetch (h.node id) fun fn => insist fn.extensible (.done ())
    | _ => .blocked "slice missing"

theorem method_ready (s : Bool) : Trace (method s) intrinsic () intrinsic := by
  have dispatch : Flow.OrdinaryAccess.Dispatches machine (fun _ _ _ => .done .typeError) deny :=
    fun _ _ _ => Flow.Effect.Implements.done _
  rw [Trace,Flow.Linear.trace_iff,method,Flow.Linear.sequence,implementation_eq
    (Flow.OrdinaryAccess.get_iff dispatch (holder s) sliceKey (.object (holder s)) 2),
    Objects.get_iff.mp (method_found s)]
  cases s <;> rfl

def rejected (s : Bool) (rs : List Receiver) : Code Unit Record :=
  Flow.Linear.observe (rs.map fun r _ => (startGate s r.slots).isSome) (.done (.rejected rs))

theorem rejected_iff {rs : List Receiver} :
    Sample.Seen (rejected s rs) results ↔
    (∀ r ∈ rs, (borrowed s r).isSome = true) ∧ results = .rejected rs := by
  have same : (rs.map (fun r (_ : Unit) => (startGate s r.slots).isSome)).all (· ()) =
      rs.all (fun r => (borrowed s r).isSome) := by
    induction rs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.all_cons,List.all_cons,ih];rfl
  rw [Sample.Seen,rejected,Flow.VM.execution_iff,Flow.Linear.observe_iff,same,Values.checked_all,
    Flow.Runs.done_iff,and_iff_left rfl]
  exact and_congr Iff.rfl eq_comm

def program : BufferSlice.Program → Code Unit Record
  | .property s => (isolate intrinsic (method s)).bind fun _ => .done .property
  | .throws s rs => rejected s rs
  | .slices s n trials =>
    (projected (calls s n trials) initial DataViews.zeros).bind fun receipt =>
      .done (.returned receipt)

theorem program_iff (mode : Bool) : Sample.Seen (program p) results ↔ Runs mode p results := by
  cases p with
  | property s =>
    rw [Sample.Seen,program,Query.trace,Query.bind,Query.run,
      Flow.Linear.trace_iff.mp (method_ready s)]
    constructor
    · intro ok;cases ok;exact .property (BufferSlice.extensible s)
    · intro ok;cases ok;rfl
  | throws s rs =>
    rw [program,rejected_iff]
    constructor
    · rintro ⟨all,rfl⟩;exact .throws all
    · intro ok;cases ok with | throws all => exact ⟨all,rfl⟩
  | slices s n xs =>
    rw [Sample.Seen,program,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨out,⟨⟩,first,last⟩
      cases last
      exact .slices (projected_calls.mp (Flow.VM.execution_iff.mpr first))
    · intro ok
      cases ok with
      | slices ran => exact ⟨_,(),Flow.VM.execution_iff.mp (projected_calls.mpr ran),.done⟩

def File (p : BufferSlice.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferSlice.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mpr ran⟩

theorem check_iff : BufferSlice.check p = true ↔ File p := by
  rw [BufferSlice.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferSlice.lex strict src ts ∧ BufferSlice.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferSlice.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferSlice.lex body = .ok ts) (parsed : BufferSlice.parse ts = some p)
    (ok : BufferSlice.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferSlice.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.BufferSliceComposition
