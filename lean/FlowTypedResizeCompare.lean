import FlowTypedResizeMemory
import Test262IteratorResizeEditCompare

/-! Compare normalized elements of the requested view in index order.
An absent observation imposes no read or in-bounds requirement. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedResizeComposition
open IteratorResize (Buffer Region)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Element)
open ForOf.Resize (scalar conversion load)
open TypedArrayResize (format)
open Flow.Linear (Code require fetch)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {le : Bool} {b : Block} {s : Buffer} {n i m : Nat} {h t : Bytes}
open IteratorResizeCallback (concrete normalize)
open IteratorResizeEdit (Compared Equal)
open Values (Datum)
variable {r : Region} {xs : List Datum} {d : Datum}

def item (r : Region) (e : Element) (le : Bool) (b : Block) (i : Nat) (d : Datum) :
    Code Unit Unit :=
  fetch (concrete r e le b i) fun x =>
    fetch (normalize x) fun out => expect (out = d)

theorem item_iff : Trace (item r e le b i d) () () () ↔
    ∃ x, concrete r e le b i = some x ∧ normalize x = some d := by
  rw [item,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs]
  apply exists_congr
  intro x
  rw [Flow.Linear.fetch_runs]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨v,ok,ran⟩
    cases expect_iff.mp (Flow.VM.execution_iff.mpr ran)
    exact ok
  · intro ok
    exact ⟨_,ok,Flow.VM.execution_iff.mp (expect_iff.mpr rfl)⟩

def compareItems (r : Region) (e : Element) (le : Bool) (b : Block) :
    Nat → List Datum → Code Unit Unit
  | _,[] => .done ()
  | i,d::ds => (item r e le b i d).bind fun _ => compareItems r e le b (i+1) ds

theorem items_iff : Trace (compareItems r e le b i xs) () () () ↔ Compared r e le b i xs := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .done,fun _ => .refl⟩
  | cons d ds ih =>
    rw [compareItems,followed,item_iff,ih]
    constructor
    · rintro ⟨⟨_,load,convert⟩,tail⟩; exact .step load convert tail
    · intro ok
      cases ok with | step load convert tail => exact ⟨⟨_,load,convert⟩,tail⟩

def compareView (r : Region) (e : Element) (le : Bool) (b : Block) (xs : List Datum) :
    Code Unit Unit :=
  require ((r.record e b).length.getD 0 = xs.length) (compareItems r e le b 0 xs)

theorem compare_iff : Trace (compareView r e le b xs) () () () ↔ Equal r e le b xs := by
  rw [compareView,required,items_iff]
  exact Iff.rfl

end JsProof.Test262.TypedResizeComposition
