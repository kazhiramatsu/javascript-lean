import FlowBufferSlotsGroup
import FlowLinearOptional
import Test262BufferMove

/-!
Paint the initial Uint8Array one lane at a time. Allocate the target
before copying. The fresh target starts with the retained prefix
and zero extension. Then detach the source. Both methods use this
sequence and differ only in the target limit policy.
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


def paintByte (id i n : Nat) : Code Bytes Unit :=
  fetch (DataViews.Format.uint8.encode (sizeValue n)) fun
    | (word,false) => .read fun h => .write ((lane id i true).write word h) (.done ())
    | (_,true) => .blocked "variable encoding on a byte lane"

theorem byte_eq (id i n : Nat) (data : Bytes) :
    Flow.Linear.store (paintByte id i n) data = Move.write id i n data := by
  rw [paintByte,store_fetch,Move.write]
  cases DataViews.Format.uint8.encode (sizeValue n) with
  | none => rfl
  | some pair => obtain ⟨word,flag⟩ := pair; cases flag <;> rfl

def fill (id : Nat) : Nat → List Nat → Code Bytes Unit
  | _,[] => .done ()
  | i,n::ns => (paintByte id i n).bind fun _ => fill id (i+1) ns

theorem fill_eq (id i : Nat) (ns : List Nat) (data : Bytes) :
    Flow.Linear.store (fill id i ns) data = paint id i ns data := by
  induction ns generalizing i data with
  | nil => rfl
  | cons n ns ih =>
    rw [fill,store_then,byte_eq,paint]
    exact continue_eq fun h => ih _ h

theorem encoded {id i : Nat} {ns : List Nat} (done : Trace (fill id i ns) bytes () after)
    (le : Bool) : Painted id le i ns bytes after := by
  rw [Trace,store_trace,fill_eq] at done
  exact paint_sound done le

def transfer (op : Method) (len : Option Nat) (b : Slots) : Code Bytes Move.Result :=
  match b with
  | .array old cap => fetch (Slots.create false (len.getD old) (op.keep cap)) fun dest =>
    .read fun h =>
      .write (Move.copied 0 2 old dest.size h)
        (fetch b.detach fun detached => .done ⟨detached,dest⟩)
  | _ => .blocked "expected live unshared source"

theorem transfer_eq (op : Method) (len : Option Nat) (b : Slots) (data : Bytes) :
    effect (transfer op len b) data =
    (perform op len b).map (fun r => (r,Move.copied 0 2 b.size r.dest.size data)) := by
  cases b with
  | array old cap =>
    rw [transfer,perform]
    cases Slots.create false (len.getD old) (op.keep cap) <;> rfl
  | _ => rfl

theorem transfer_iff :
    Trace (transfer op len b) bytes result after ↔
    Performed op len b result ∧ after = Move.copied 0 2 b.size result.dest.size bytes := by
  rw [Trace,trace_iff,transfer_eq,← performed_iff]
  cases perform op len b with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some r =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

theorem transferred (done : Trace (transfer op len b) bytes result after) :
    Copy 0 2 b.size result.dest.size bytes after ∧
    ∃ cap, result.source = .detached cap := by
  obtain ⟨ok,rfl⟩ := transfer_iff.mp done
  refine ⟨copy_bytes (by decide) _ _ _,?_⟩
  cases ok;exact ⟨_,rfl⟩

end JsProof.Test262.BufferMoveComposition
