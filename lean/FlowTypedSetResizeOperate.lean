import FlowTypedSetResizeGet

/-! The source proxy has address 1. Non-object source operands and
non-primitive element writes do not belong to this execution profile. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResizeComposition
open TypedSetResize
open Objects (Heap Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (Operation Frame Action Phase Status)
open IteratorResize (Region owner)
open Flow.Linear (Code effect machine expansion sequence require fetch store)
open DataViewFlow (Trace)
open Values (Datum Number)
open GeneratorMeta (V)
variable {r : Region} {e : Element} {le : Bool} {b t u : Block} {k : Key}
  {i n m j : Nat} {x : Datum} {v : V} {p : Call} {q f : Frame} {act : Action}
  {phase : Phase} {result : Status}
open Flow.Linear (isolate)
variable {y : Number} {id : Nat}

def numeric : V → Code State Number
  | .primitive d => fetch (TypedArrayWrite.scalar false d) fun
    | .normal (.number y) => .done y
    | _ => .blocked "non-numeric result"
  | _ => .blocked "non-primitive conversion"

theorem numeric_effect (v : V) (b : Block) (n : Nat) :
    (effect (numeric v) ⟨b,n⟩).map (fun out =>
      (Objects.Completion.normal out.1,heap out.2.block out.2.requested)) =
      number (heap b n) v := by
  cases v with
  | object | symbol => rfl
  | primitive d =>
    rw [numeric,number]
    cases TypedArrayWrite.scalar false d with
    | none => rfl
    | some status =>
      cases status with
      | normal x => cases x <;> rfl
      | _ => rfl

theorem numeric_iff : Trace (numeric v) ⟨b,n⟩ y ⟨t,m⟩ ↔
    number (heap b n) v = some (.normal y,heap b n) ∧ b = t ∧ n = m := by
  rw [Trace,Flow.Linear.trace_iff,← numeric_effect]
  cases v with
  | object | symbol => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩
  | primitive d =>
    rw [numeric]
    cases TypedArrayWrite.scalar false d with
    | none => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩
    | some status =>
      cases status with
      | normal x =>
        cases x with
        | number =>
          constructor
          · intro ok; cases ok; exact ⟨rfl,rfl,rfl⟩
          · rintro ⟨eq,rfl,rfl⟩; cases eq; rfl
        | _ => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩
      | _ => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩

def asObject : V → Code State Nat
  | .object i => .done i
  | _ => .blocked "expected proxy source"

theorem object_iff : Trace (asObject v) ⟨b,n⟩ i ⟨t,m⟩ ↔
    box (heap b n) v = some (.normal i,heap b n) ∧ b = t ∧ n = m := by
  rw [Trace,Flow.Linear.trace_iff]
  cases v with
  | object =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨eq,rfl,rfl⟩; cases eq; rfl
  | _ => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩

def save (r : Region) (e : Element) (le : Bool) (i : Nat) (x : Datum) : Code State Unit :=
  .read fun s => (isolate s.block (put r e le i x)).bind fun out =>
    .write ⟨out.2,s.requested⟩ (.done ())

theorem save_iff : Trace (save r e le i x) ⟨b,n⟩ () ⟨t,m⟩ ↔ Stored r e le i x b t ∧ n = m := by
  rw [Trace,save,Flow.VM.execution_iff,Flow.Runs.read_iff,Flow.Runs.bind_iff,← stored_iff]
  constructor
  · rintro ⟨⟨⟨⟩,u⟩,_,head,tail⟩
    cases Flow.Runs.write_iff.mp tail
    exact ⟨Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp head).1,rfl⟩
  · rintro ⟨run,rfl⟩
    exact ⟨((),t),⟨b,n⟩,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
      .write .done⟩

end JsProof.Test262.TypedSetResizeComposition
