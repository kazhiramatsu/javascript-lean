import FlowBufferMoveForm

/-!
The original and destination getters see the actual moved slots.
The final loop observes the target image at every index. Its
equivalence to Seen checks independence of byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMoveComposition
open Values Objects Objects.Buffers Objects.Buffers.Move Flow.Linear BufferMove
open DataViews (Bytes zeros)
open DataViewFlow (Trace)
variable {p : BufferMove.Program} {strict : Bool} {x : HeapImage}
  {b : Slots} {op : Method} {len : Option Nat} {result : Move.Result} {bytes after : Bytes}


def sameByte (h : Bytes) (i : Nat) (d : Datum) : Bool :=
  match Move.peek 2 h true i with
  | .primitive v => Harness.same v d
  | _ => false

def inspectBytes : Nat → List Datum → Code Bytes Unit
  | _,[] => .done ()
  | i,d::ds => .read fun data =>
    Flow.Linear.require (sameByte data i d = true) (inspectBytes (i+1) ds)

theorem inspect_iff {i : Nat} {ds : List Datum} :
    Flow.Runs machine (inspectBytes i ds) x.after () after ↔ Seen x i ds ∧ after = x.after := by
  rw [← readBytes_iff]
  induction ds generalizing i with
  | nil =>
    constructor
    · intro done;cases done;exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩;exact .done
  | cons d ds ih =>
    rw [inspectBytes,Flow.Runs.read_iff,require_iff,readBytes,Bool.and_eq_true,ih,and_assoc]
    rfl

def getSlot (b : Slots) (k : Accessor) (d : Option Datum) (tail : Code Bytes Unit) :=
  (isolate b (BufferSlotsComposition.report k d)).bind fun _ => tail

theorem getSlot_iff {k : Accessor} {d : Option Datum} {tail : Code Bytes Unit} :
    Flow.Runs machine (getSlot b k d tail) bytes () after ↔
      BufferSlots.Observes k b d ∧ Flow.Runs machine tail bytes () after := by
  rw [getSlot,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨n,t⟩,m,read,last⟩
    obtain ⟨probe,rfl⟩ := isolate_iff.mp read
    exact ⟨(BufferSlotsComposition.report_iff.mp (Flow.VM.execution_iff.mpr probe)).1,last⟩
  · rintro ⟨seen,last⟩
    exact ⟨(_,b),bytes,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
      (BufferSlotsComposition.report_iff.mpr ⟨seen,rfl,rfl⟩),rfl⟩,last⟩

def verify (p : BufferMove.Program) (x : HeapImage) : Code Bytes Unit :=
  getSlot x.result.source (.byteLength false) (some p.sourceLength) <|
  Flow.Linear.require (sliceDenied x.result.source = true) <|
  getSlot x.result.dest .resizable p.resizable <|
  getSlot x.result.dest (.byteLength false) (some p.destLength) <|
  getSlot x.result.dest (.maxByteLength false) p.maximum <|
  Flow.Linear.require (x.target.length = some p.expected.length) <|
  inspectBytes 0 p.expected

theorem verify_iff :
    Trace (verify p x) x.after () after ↔ Checked p x ∧ after = x.after := by
  rw [Trace,Flow.VM.execution_iff,verify,getSlot_iff,require_iff,sliceDenied_iff,
    getSlot_iff,getSlot_iff,getSlot_iff,require_iff,inspect_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩;exact ⟨⟨a,b,c,d,e,f,g⟩,h⟩
  · rintro ⟨⟨a,b,c,d,e,f,g⟩,h⟩;exact ⟨a,b,c,d,e,f,g,h⟩

end JsProof.Test262.BufferMoveComposition
