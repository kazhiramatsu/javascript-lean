import FlowBufferMoveBytes

/-!
The resulting heap image records the actual pre-detachment bytes.
The machine's effective store contains the target image. Both are
derived by executing the plan, without an external proposed witness.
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


def form (p : BufferMove.Program) : Code Bytes HeapImage :=
  fetch (Slots.create false p.size p.limit) fun b =>
    Flow.Linear.require ((live 0 b.size b.limit).length = some p.contents.length) <|
    (fill 0 0 p.contents).bind fun _ =>
      .read fun initial =>
        (transfer p.method p.length b).bind fun moved => .done ⟨b,initial,moved⟩

theorem form_eq (p : BufferMove.Program) :
    effect (form p) zeros = (prepare p).map fun x => (x,x.after) := by
  rw [form,Flow.Linear.lookup,prepare,source]
  cases Slots.create false p.size p.limit with
  | none => rfl
  | some b =>
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.require]
    split
    · rw [resume,fill_eq]
      cases paint 0 0 p.contents zeros with
      | none => rfl
      | some initial =>
        dsimp only [Bind.bind,Option.bind]
        rw [effect,Flow.Linear.sequence,transfer_eq]
        cases perform p.method p.length b <;> rfl
    · rfl

theorem formed : Trace (form p) zeros x after ↔ Formed p x ∧ after = x.after := by
  rw [Trace,trace_iff,form_eq,← prepare_iff]
  cases prepare p with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some y =>
    constructor
    · intro done;cases done;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

theorem stages (done : Trace (form p) zeros x after) :
    Trace (fill 0 0 p.contents) zeros () x.before ∧
      Trace (transfer p.method p.length x.initial) x.before x.result after := by
  obtain ⟨ok,rfl⟩ := formed.mp done
  rw [Trace,store_trace,fill_eq]
  exact ⟨ok.written,transfer_iff.mpr ⟨ok.transfer,rfl⟩⟩

end JsProof.Test262.BufferMoveComposition
