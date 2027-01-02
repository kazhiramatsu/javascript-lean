import FlowTypedSetCastResizeCast
import FlowTypedWriteHook

/-! A source getter and each value conversion use the same call table.
Only the final byte vector is merged into the post-conversion block. -/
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
open TypedWriteComposition (via via_eq)
open Flow.TypedTransfer (Port Models standard standard_models)
open Flow.Linear (require_eq)
open Objects.Assign (indexKey)

def put (p : TypedSetCastResize.Program) (id i : Nat) (x : V) :
    Code Local (Objects.Completion Unit) :=
  require (id = layout.id) <| .read fun h =>
    (isolate (active h) (via (primitive p) layout (indexKey i) x)).bind fun
      | (.normal true,s) =>
        require (s.capacity = .live s.heap.extra.block.size) <|
          let last := {s.heap.extra.block with data:=s.bytes}
          .write {s.heap with extra:={s.heap.extra with block:=last}} (.done (.normal ()))
      | _ => .blocked "indexed write did not complete normally"

theorem put_effect (p : TypedSetCastResize.Program) (id i : Nat) (x : V) (h : Local) :
    effect (put p id i x) h = p.put h id i x := by
  by_cases target : id = layout.id
  · subst id
    rw [put,require_eq,Program.put]
    apply continue_eq
    intro _
    rw [effect,sequence,isolate_eq,via_eq (hook:=p.primitive) (primitive_effect p) p.calls]
    cases TypedArrayWrite.setIndexed p.primitive p.calls layout
        (active h) (indexKey i) x (.object layout.id) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨result,s⟩
      cases result with
      | typeError | throwValue => rfl
      | normal value =>
        cases value with
        | false => rfl
        | true =>
          dsimp only [Option.map,Option.bind,Bind.bind]
          rw [require_eq]
          apply continue_eq
          intro _
          rfl
  · rw [put,require_eq,Program.put]
    unfold guard
    rw [ite_eq_right target]; rfl

def port (p : TypedSetCastResize.Program) : Port State :=
  {standard p.machine with fire:=fire p,put:=put p}

theorem models (p : TypedSetCastResize.Program) : Models (port p) p.machine :=
  let std := standard_models p.machine
  ⟨dispatches p,std.number,std.box,put_effect p,std.copy⟩

end JsProof.Test262.TypedSetCastResizeComposition
