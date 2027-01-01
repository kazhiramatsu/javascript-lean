import FlowLinear
import ObjectCallbackFrames

/-! OrdinaryCallBindThis for callback entry. Primitive boxing is the
only branch with a heap effect. The caller chooses its realm and records
the actual wrapper in its own store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.CallbackReceiver
open Objects Objects.ArrayCallback

variable {S : Type}

def bind (box : Assign.Boxing S) (global : ObjectId) (strict : Bool) (x : Objects.Value) :
    Linear.Code (Heap S) Objects.Value :=
  if strict then .done x else
    match x with
    | .object _ => .done x
    | .primitive .null | .primitive .undef => .done (.object global)
    | _ => .read fun h => Linear.fetch (box h x) fun (out,t) =>
      match out with
      | .normal i => .write t (.done (.object i))
      | _ => .blocked "receiver allocation"

theorem bind_eq (box : Assign.Boxing S) (global : ObjectId) (strict : Bool)
    (x : Objects.Value) (h : Heap S) :
    Linear.effect (bind box global strict x) h = bindThis box global strict h x := by
  cases strict with
  | true => rfl
  | false =>
    have fresh (v : Objects.Value) (ready : boxable v = true) :
        Linear.effect (bind box global false v) h = bindThis box global false h v := by
      have call : bind box global false v = .read fun s => Linear.fetch (box s v)
          fun (out,t) => match out with
          | .normal i => .write t (.done (.object i))
          | _ => .blocked "receiver allocation" := by
        cases v with
        | symbol => rfl
        | object => cases ready
        | primitive p => cases p <;> first | rfl | cases ready
      have old : bindThis box global false h v = (do
          let (.normal i,t) ← box h v | none
          return (.object i,t)) := by
        cases v with
        | symbol => rfl
        | object => cases ready
        | primitive p => cases p <;> first | rfl | cases ready
      rw [call,old,Linear.effect]
      cases box h v with
      | none => rfl
      | some r => rcases r with ⟨o,t⟩; cases o <;> rfl
    cases x with
    | object => rfl
    | symbol => exact fresh _ rfl
    | primitive p => cases p <;> first | rfl | exact fresh _ rfl

variable {box : Assign.Boxing S} {global : ObjectId} {strict : Bool}
  {x y : Objects.Value} {h t : Heap S}

theorem bind_iff : Runs Linear.machine (bind box global strict x) h y t ↔
    BindsThis box global h strict x y t := by
  rw [Linear.runs_iff, bind_eq, bindThis_iff]

theorem trace_iff :
    VM.Trace Linear.expansion (VM.start (bind box global strict x) h) (VM.start (.done y) t) ↔
      BindsThis box global h strict x y t :=
  VM.execution_iff.trans bind_iff

theorem fresh {proto : Objects.Value → Option ObjectId}
    {record : S → ObjectId → Objects.Value → S} (eligible : boxable x = true)
    (trace : VM.Trace Linear.expansion
      (VM.start (bind (Assign.freshBox proto record) global false x) h) (VM.start (.done y) t)) :
    ∃ j o, y = .object j ∧ Assign.wrapper proto x = some o ∧ h.node j = none ∧
      t.node j = some o ∧ t.extra = record h.extra j x :=
  wrapper_fresh eligible (trace_iff.mp trace)

end JsProof.Flow.CallbackReceiver
