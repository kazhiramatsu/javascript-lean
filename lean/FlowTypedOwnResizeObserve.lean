import FlowTypedOwnResizeJoin
import FlowTypedOwnArray
import FlowTypedStoragePresence
import FlowClassEvents

/-! Membership probes are independent of the stored byte values and of
prototype depth. Record the answers in source order. The alternate
branch reflects the freshly observed view and joins that actual array. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResizeComposition
open TypedOwnResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open TypedArrayFamily (Family Features)
open Values (Text)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {b : Block} {s : Text}
  {p : TypedOwnResize.Program} {has fixed : Bool} {cs : List Change}
open TypedOwnResize.Projection (hasKeys)
open Objects.TypedArrays.Keys (plan value)
open Objects.Assign (indexKey)
open Flow.TypedOwn (Reflected reflected_iff)
open Objects (Heap)
open Objects.DataViews (Bytes)

def Probed (w : Witness) :=
  ∀ (S : Type) (h : Heap S) (le : Bool) (bytes : Bytes) (fuel i : Nat), i < 5 →
    Trace (TypedStorage.has ⟨w,le,bytes⟩ (indexKey i) fuel) h
      (decide (i < w.length.getD 0)) h

theorem queried_iff : (Probed w ∧ Rendered (hasKeys (w.length.getD 0)) s) ↔ Checks w s :=
  ⟨fun ⟨run,rendered⟩ => ⟨fun S h le b f i small =>
      TypedStorage.has_iff.mp (run S h le b f i small),rendered_iff.mp rendered⟩,
    fun ⟨run,joined⟩ => ⟨fun S h le b f i small =>
      TypedStorage.has_iff.mpr (run S h le b f i small),rendered_iff.mpr joined⟩⟩

def sweep {S : Type} (a : TypedArrayIndex.Snapshot) (fuel : Nat) (xs : List Nat) :
    Code (Heap S) (List Bool) :=
  Flow.Events.compile (fun i => TypedStorage.has a (indexKey i) fuel) xs

theorem answers {S : Type} (h : Heap S) (le : Bool) (data : Bytes) (fuel : Nat)
    (read : Probed w) {xs : List Nat} (small : ∀ i ∈ xs, i < 5) :
    Trace (sweep ⟨w,le,data⟩ fuel xs) h (xs.map fun i => decide (i < w.length.getD 0)) h := by
  rw [Trace,Flow.VM.execution_iff,sweep]
  induction xs with
  | nil => exact .done
  | cons i xs ih =>
    exact Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp (read S h le data fuel i
      (small i (List.Mem.head _))),ih (fun j m => small j (.tail _ m)),rfl⟩

def Keys (w : Witness) (s : Text) :=
  ∀ proto, let o : Objects.Object := {prototype:=proto}
           let p := plan w o
           Reflected w o 1 ∧ Projection.array (p.expand.map value) = p.object 1 ∧
           Rendered (p.expand.map value) s

theorem keys_iff : Keys w s ↔ Listed w s :=
  forall_congr' fun _ => and_congr reflected_iff (and_congr Iff.rfl rendered_iff)

def Tested (has : Bool) (w : Witness) (s : Text) :=
  if has then Probed w ∧ Rendered (hasKeys (w.length.getD 0)) s else Keys w s

theorem tested_iff : Tested has w s ↔ Observed has w s := by
  cases has with
  | false => exact keys_iff
  | true => exact queried_iff

end JsProof.Test262.TypedOwnResizeComposition
