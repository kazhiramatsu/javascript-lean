import FlowResizeBorrowedSliceBound

/-! A successful abstract slice on a valid image always fits the
concrete execution budget. This also covers missing indices and
views that become out of bounds during argument conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open Objects.ArraySearch (truncate toLength)
open IteratorResizeSlice (request reset)

theorem budget (image : Image e le a.source b)
    (ok : Objects.ArrayUpdate.Executes (a.ops (format e).big) (reset h) (request args)
      (.normal (.object i),t) n) : n ≤ 9 := by
  obtain ⟨p,u,prepare,_,_,cost⟩ := Objects.ArrayUpdate.success ok
  rw [← cost]
  let ops := a.ops (format e).big
  let len := (a.view.record e b).length.getD 0
  have boxed : Objects.ArraySearch.toObject ops.base (reset h) (cut args).receiver =
      some (.normal owner,reset h) := rfl
  have got : Objects.ArrayEdit.measure ops (reset h) owner =
      some (.normal (truncate (.ofNat len)),reset h) := by
    rw [Objects.ArrayEdit.measured (IteratorResizeSlice.length (a:=a) image h)]
    rfl
  have small : toLength (truncate (.ofNat len)) ≤ 8 := by
    rw [Objects.ArraySearch.length_nat (IteratorResizeSlice.short image a.view)]
    exact short image a.view
  change (Objects.ArrayEdit.prepare ops (reset h) (cut args)).map
    (Objects.Outcome.map Objects.ArrayUpdate.Plan.cut) = some (.normal p,u) at prepare
  obtain ⟨⟨reply,m⟩,built,eq⟩ := Objects.Assign.map_some prepare
  cases reply with
  | normal plan =>
    cases eq
    exact prepared_short boxed got small built
  | _ => cases eq

theorem bounded_iff (image : Image e le a.source b) :
    Trace (copy a (format e).big args 9) h i t ↔ a.Copied (format e).big h args i t := by
  rw [copy_iff]
  exact ⟨fun ⟨edited,work,ran,_⟩ => ⟨edited,work,ran⟩,
    fun ⟨edited,work,ran⟩ => ⟨edited,work,ran,budget image ran⟩⟩

end JsProof.Test262.BorrowedSlice
