import FlowTypedOrdinarySteps
import Test262TypedArrayDeleteRemove
import Test262TypedArrayWriteBytes

/-! An indexed delete consults the witness only. It never loads an
element. Ordinary properties use the local descriptor, calling no
getter and changing the heap only when that property is configurable. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayDeleteComposition
open TypedArrayDelete
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {a : Snapshot} {h t : Store} {strict : Bool} {arg : Text}

def remove (a : Snapshot) (key : Key) : Code Store Bool :=
  fetch (TypedArrayIndex.route key) fun route =>
    match route with
    | .numeric n => .done (TypedArrayWrite.position a.record n).isNone
    | .ordinary => .read fun s => fetch (s.node 0) fun o =>
      match o.own key with
      | none => .done true
      | some d =>
        if d.configurable then .write (s.setNode 0 (o.erase key)) (.done true)
        else .done false

theorem no_read (a : Snapshot) (n : Values.Number) :
    (TypedArrayWrite.position a.record n).isNone = (a.descriptor n).isNone := by
  cases index : TypedArrayWrite.position a.record n with
  | none => rw [TypedArrayIndex.absent_iff.mpr (TypedArrayWrite.invalid_iff.mp index)]; rfl
  | some i =>
    have hit := TypedArrayIndex.descriptor_iff (a := a) |>.mpr
      ⟨i,TypedArrayWrite.position_iff.mp index,rfl⟩
    rw [hit]; rfl

theorem remove_eq (a : Snapshot) (key : Key) (s : Store) :
    effect (remove a key) s = removeAt a.descriptor s key := by
  rw [remove,Flow.Linear.lookup,removeAt]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some route =>
    cases route with
    | numeric n =>
      change some ((TypedArrayWrite.position a.record n).isNone,s) = some ((a.descriptor n).isNone,s)
      rw [no_read]
    | ordinary =>
      dsimp only [Option.bind_eq_bind,Option.bind,effect]
      rw [Flow.Linear.lookup]
      cases s.node 0 with
      | none => rfl
      | some o =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases o.own key with
        | none => rfl
        | some d => dsimp only; cases d.configurable <;> rfl

theorem remove_iff {key : Key} {yes : Bool} :
    Flow.Runs machine (remove a key) h yes t ↔ Removal a h key yes t := by
  rw [Flow.Linear.runs_iff,remove_eq,removal_iff]

end JsProof.Test262.TypedArrayDeleteComposition
