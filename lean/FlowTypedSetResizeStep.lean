import FlowTypedSetResizeOperate

/-! Use the actual transfer actions and their dependent continuations.
Only the two resource-sensitive operations have special dispatch. -/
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
variable {A : Type}

def resume (op : Code State A) (cont : A → Frame) : Code State Frame :=
  op.bind fun a => .done (cont a)

theorem resume_iff {op : Code State A} {cont : A → Frame} :
    Trace (resume op cont) ⟨b,n⟩ q ⟨t,m⟩ ↔
      ∃ a, Trace op ⟨b,n⟩ a ⟨t,m⟩ ∧ cont a = q := by
  rw [resume,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,_,ran,done⟩
    cases done
    exact ⟨a,Flow.VM.execution_iff.mpr ran,rfl⟩
  · rintro ⟨a,ran,rfl⟩
    exact ⟨a,_,Flow.VM.execution_iff.mp ran,.done⟩

def perform (p : Call) (e : Element) (le : Bool) : Action → Code State Frame
  | .jump q => .done q
  | .perform (.number v) _ cont => resume (numeric v) cont
  | .perform (.box v) _ cont => resume (asObject v) cont
  | .perform (.get id k) _ cont => require (id = 1) (resume (get p e k) cont)
  | .perform (.put id i (.primitive x)) _ cont =>
    require (id = owner) (resume (save p.region e le i x) cont)
  | _ => .blocked "unsupported transfer action"

theorem require_iff {P : Prop} [Decidable P] {op : Code State A} {a : A} :
    Trace (require P op) ⟨b,n⟩ a ⟨t,m⟩ ↔ P ∧ Trace op ⟨b,n⟩ a ⟨t,m⟩ := by
  rw [Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,Flow.Linear.require_iff]

theorem performs_iff : Trace (perform p e le act) ⟨b,n⟩ q ⟨t,m⟩ ↔
    Performs p e le b n act t m q := by
  constructor
  · intro ok
    cases act with
    | blocked => cases Flow.VM.execution_iff.mp ok
    | jump => cases Flow.VM.execution_iff.mp ok; exact .jump
    | perform op phase cont =>
      cases op with
      | number =>
        obtain ⟨d,val,rfl⟩ := resume_iff.mp ok
        obtain ⟨number,rfl,rfl⟩ := numeric_iff.mp val
        exact .convert number
      | box =>
        obtain ⟨d,val,rfl⟩ := resume_iff.mp ok
        obtain ⟨object,rfl,rfl⟩ := object_iff.mp val
        exact .object object
      | get =>
        rw [perform,require_iff,resume_iff] at ok
        obtain ⟨rfl,x,read,rfl⟩ := ok
        exact .get (get_iff.mp read).1 (get_iff.mp read).2
      | put id i v =>
        cases v with
        | primitive x =>
          rw [perform,require_iff,resume_iff] at ok
          obtain ⟨rfl,⟨⟩,write,rfl⟩ := ok
          obtain ⟨stored,rfl⟩ := save_iff.mp write
          exact .put stored
        | _ => cases Flow.VM.execution_iff.mp ok
      | copy => cases Flow.VM.execution_iff.mp ok
  · intro ok
    cases ok with
    | jump => exact .refl
    | convert number => exact resume_iff.mpr ⟨_,numeric_iff.mpr ⟨number,rfl,rfl⟩,rfl⟩
    | object box => exact resume_iff.mpr ⟨_,object_iff.mpr ⟨box,rfl,rfl⟩,rfl⟩
    | get read changed =>
      rw [perform,require_iff,resume_iff]
      exact ⟨rfl,_,get_iff.mpr ⟨read,changed⟩,rfl⟩
    | put stored =>
      rw [perform,require_iff,resume_iff]
      exact ⟨rfl,(),save_iff.mpr ⟨stored,rfl⟩,rfl⟩

end JsProof.Test262.TypedSetResizeComposition
