import Test262TypedSetCastResize
import FlowTypedTransferConvert
import FlowTypedResizeBlock

/-! The valueOf handler logs its operation before attempting resize.
A prefix update is committed only on the supported successful path. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCastResizeComposition
open TypedSetCastResize
open Flow.Linear (Code effect sequence fetch require isolate isolate_eq lookup_eq continue_eq)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open Values (Datum Number)
open Compound.BinaryArithmetic (sum)
open Objects (Completion Resizable.resize)
open Objects.TypedArrays.Transfer (End)
variable {p : TypedSetCastResize.Program} {h t : Local} {s u : State} {op : TypedSetCastResize.Op} {v : V}
  {z : End State}
open Objects.Resizable (Block resize)
open TypedResizeComposition (adjust adjust_effect)

def changeBlock (op : TypedSetCastResize.Op) : Code State V := .read fun s =>
  let logged := {s with log:=op::s.log}
  .write logged <|
  fetch (sum (.ofNat s.block.size) op.adjust.one) fun x =>
    match Objects.DataViews.toIndex x with
    | .error _ => .blocked "invalid new length"
    | .ok n =>
      (isolate s.block (adjust 7 n true)).bind fun
      | (false,_) => .blocked "resize failed"
      | (true,b) =>
        let prior := op.current logged
        fetch (Objects.Update.adjust sum op.prefixUpdate.dir prior) fun value =>
          .write (op.commit {logged with block:=b} value)
            (.done (op.prefixUpdate.returned prior value))

theorem change_effect (op : TypedSetCastResize.Op) (s : State) : effect (changeBlock op) s = change op s := by
  rw [changeBlock,effect,effect,change]
  apply lookup_eq
  intro x
  cases Objects.DataViews.toIndex x with
  | error => rfl
  | ok n =>
    dsimp only
    rw [sequence,isolate_eq,adjust_effect]
    cases resize 7 s.block n true with
    | mk ok b =>
      cases ok with
      | false => rfl
      | true => apply lookup_eq; intro; rfl

theorem changed_step (run : Trace (changeBlock op) s v u) : Changed op s v u :=
  changed ((change_effect op s).symm.trans (Flow.Linear.trace_iff.mp run))

def invoke (op : TypedSetCastResize.Op) : Code Local (Objects.Completion V) :=
  Flow.Linear.onBlocked
    (.read fun h => (isolate h.extra (changeBlock op)).bind fun pair =>
      .write {h with extra:=pair.2} (.done (.normal pair.1)))
    (.done .typeError)

theorem invoke_effect (op : TypedSetCastResize.Op) (h : Local) :
    effect (invoke op) h = some (op.body h) := by
  rw [invoke,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,effect,effect,sequence,
    isolate_eq,change_effect,TypedSetCastResize.Op.body]
  cases change op h.extra with
  | none => rfl
  | some pair => cases pair; rfl

end JsProof.Test262.TypedSetCastResizeComposition
